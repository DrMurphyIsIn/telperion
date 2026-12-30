"""The door for foreign Lean (Track B, TB-1; the sandbox note v0.1, FIT by bb with s-1 to s-7).

Every build or replay of FOREIGN input (text, a lakefile, a project or a module Telperion did not render itself) is to
go through `run_confined`. TB-1 adds the door alone, with no backend: on every machine it refuses, and nothing in src
calls it yet (the routing is B-2; the bubblewrap backend is B-3). Until both land, foreign Lean is not confined by
this module.

What the door does, in this order:
- F-OWN: our own text is refused here. It runs on its own measured path (bb's Q-5 on the note).
- F-MAC: on macOS, foreign input is refused (the user's platform words, entries 99 and 100).
- F-ENV: a variable the caller asks to pass is refused unless it is in ENV_ALLOW. A TELPERION_ name, or a name that
  holds TOKEN, KEY or SECRET in any case, is refused by name.
- F-ROOT: each root must exist, be a directory, and resolve inside its declared place. The scratch must not lie inside
  a read-only root. Each entry of a path-valued name (PATH_VALUED: LEAN_PATH) must lie inside a declared root, by its
  text and again once resolved.
- F-NOBACKEND and F-SELFCHECK: a backend must exist for the platform and pass its own self-check.
Then a Plan is built from nothing: the roots, the scratch as the one writable place, and an environment of PATH (the
toolchain's bin, then the system's), HOME (the scratch), fixed LANG and TZ, and the allowed names. The backend's
result is returned as it gave it.

There is no switch that turns the door off. It reads no environment variable, its signature takes no extra argument,
and the backend is chosen by the platform alone.
"""
from __future__ import annotations

import platform
from dataclasses import dataclass
from enum import Enum
from pathlib import Path
from typing import Mapping, Sequence


class InputKind(str, Enum):
    FOREIGN = "foreign"
    OWN = "own"


#: The fixed refusal sentences, one per refusal code.
REFUSAL: dict[str, str] = {
    "F-MAC": "foreign Lean runs only in the Linux confinement",
    "F-NOBACKEND": "no confinement backend: {what}",
    "F-SELFCHECK": "the confinement backend failed its self-check: {part}",
    "F-ROOT": "root {name} refused: {why}",
    "F-ENV": "variable {name} is not passed into the confinement ({why})",
    "F-OWN": "our own text runs on its own measured path; the door is for foreign input (B-5)",
}
#: The names a caller may ask to pass in. PATH, HOME, LANG and TZ are the door's own.
ENV_ALLOW: frozenset[str] = frozenset({"LEAN_PATH"})
#: The allowed names whose value is a list of paths (colon-separated): each entry must lie inside a declared root.
PATH_VALUED: frozenset[str] = frozenset({"LEAN_PATH"})
FIXED_ENV: dict[str, str] = {"LANG": "C.UTF-8", "TZ": "UTC"}
SYSTEM_PATH = "/usr/bin:/bin"
_SECRET_LIKE = ("TOKEN", "KEY", "SECRET")


class ConfineRefused(Exception):
    def __init__(self, code: str, **fields: str):
        self.code = code
        self.reason = REFUSAL[code].format(**fields)
        super().__init__(f"{code}: {self.reason}")


@dataclass(frozen=True)
class Root:
    """A read-only root: `path`, which must resolve inside `inside`, its declared place."""
    name: str
    path: Path
    inside: Path


@dataclass(frozen=True)
class Roots:
    toolchain: Root
    env: Root
    project: Root
    system: tuple[Root, ...]

    def all(self) -> tuple[Root, ...]:
        return (self.toolchain, self.env, self.project, *self.system)


@dataclass(frozen=True)
class Limits:
    memory_mb: int
    processes: int
    file_mb: int
    scratch_mb: int


@dataclass(frozen=True)
class Plan:
    argv: tuple[str, ...]
    roots: Roots
    scratch: Path
    env: dict
    timeout: float
    limits: Limits


@dataclass(frozen=True)
class ConfinedResult:
    exit: int | None
    stdout: str
    stderr: str
    ended_by: str | None
    no_survivor: bool


def _backend_for(system: str):
    """The confinement backend for `system`, or None. TB-1 has none on any system; B-3 adds bubblewrap on Linux."""
    return None


def _env(env_allow: Mapping[str, str], roots: Roots, scratch: Path) -> dict:
    for name, value in env_allow.items():
        upper = name.upper()
        if upper.startswith("TELPERION_"):
            raise ConfineRefused("F-ENV", name=name, why="a TELPERION_ name")
        if any(s in upper for s in _SECRET_LIKE):
            raise ConfineRefused("F-ENV", name=name, why="a secret-like name")
        if name not in ENV_ALLOW:
            raise ConfineRefused("F-ENV", name=name, why="outside the allow-list")
        if not isinstance(value, str):
            raise ConfineRefused("F-ENV", name=name, why="not a string")
    path = f"{roots.toolchain.path.resolve() / 'bin'}:{SYSTEM_PATH}"
    return {"PATH": path, "HOME": str(scratch.resolve()), **FIXED_ENV, **dict(env_allow)}


def _check_roots(roots: Roots, scratch: Path) -> None:
    for r in roots.all():
        if not r.path.exists():
            raise ConfineRefused("F-ROOT", name=r.name, why="it does not exist")
        if not r.path.is_dir():
            raise ConfineRefused("F-ROOT", name=r.name, why="it is not a directory")
        if not r.path.resolve().is_relative_to(r.inside.resolve()):
            raise ConfineRefused("F-ROOT", name=r.name, why=f"it resolves outside {r.inside}")
    if not scratch.is_dir():
        raise ConfineRefused("F-ROOT", name="scratch", why="it is not a directory")
    s = scratch.resolve()
    for r in roots.all():
        if s.is_relative_to(r.path.resolve()):
            raise ConfineRefused("F-ROOT", name="scratch", why=f"it lies inside the read-only root {r.name}")


def _check_path_values(env_allow: Mapping[str, str], roots: Roots) -> None:
    """Each entry of a path-valued name must be absolute, hold no `..` part, and lie inside a declared root: first by
    its text (so nothing outside the roots is read), then again once resolved, under the same root (a symlink under a
    root may point outside it)."""
    for name in sorted(PATH_VALUED & set(env_allow)):
        for entry in env_allow[name].split(":"):
            p = Path(entry)
            label = f"{name} entry {entry}"
            if not p.is_absolute() or ".." in p.parts:
                raise ConfineRefused("F-ROOT", name=label, why="it is not an absolute path without '..'")
            home = next((r for r in roots.all() if p.is_relative_to(r.path)), None)
            if home is None:
                raise ConfineRefused("F-ROOT", name=label, why="it lies outside every declared root")
            if not p.resolve().is_relative_to(home.path.resolve()):
                raise ConfineRefused("F-ROOT", name=label, why=f"it resolves outside the root {home.name}")


def run_confined(argv: Sequence[str], *, roots: Roots, scratch: Path, env_allow: Mapping[str, str], timeout: float,
                 limits: Limits, input_kind: InputKind) -> ConfinedResult:
    """Run `argv` in the confinement, or raise ConfineRefused. See the module's docstring for the order of checks."""
    if input_kind is not InputKind.FOREIGN:
        raise ConfineRefused("F-OWN")
    system = platform.system()
    if system == "Darwin":
        raise ConfineRefused("F-MAC")
    env = _env(env_allow, roots, scratch)
    _check_roots(roots, scratch)
    _check_path_values(env_allow, roots)
    backend = _backend_for(system)
    if backend is None:
        raise ConfineRefused("F-NOBACKEND", what=f"none for {system} (the bubblewrap backend comes with B-3)")
    failed = backend.self_check()
    if failed:
        raise ConfineRefused("F-SELFCHECK", part=", ".join(failed))
    plan = Plan(argv=tuple(argv), roots=roots, scratch=scratch.resolve(), env=env, timeout=timeout, limits=limits)
    return backend.run(plan)
