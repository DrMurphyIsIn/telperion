"""The door for foreign Lean (Track B, TB-1; the sandbox note v0.1, FIT by bb with s-1 to s-7).

Every build or replay of FOREIGN input (text, a lakefile, a project or a module Telperion did not render itself) is to
go through `run_confined`. TB-1 added the door; B-3 adds its bubblewrap backend on Linux (confine_bwrap), chosen only
when the bwrap executable is at BWRAP. B-2a routes two places through it (below); the other places that start Lean,
lake or Comparator on foreign input are not yet routed (B-2b, B-2c, B-4), so foreign Lean there is not confined by
this module.

B-2a: every place that starts Lean on its caller's text takes a required `input_kind`, read by `kind_of`, which fails
closed. FOREIGN at verify_lean and measure_heartbeats comes here; FOREIGN at the warm server and at the closure
audit's direct mode is refused with F-CLOSED before any spawn. Other places are not yet routed (B-2b, B-2c, B-4).

What the door does, in this order:
- F-OWN: our own text is refused here. It runs on its own measured path (bb's Q-5 on the note).
- F-MAC: on macOS, foreign input is refused (the user's platform words, entries 99 and 100).
- F-ENV: a variable the caller asks to pass is refused unless it is in ENV_ALLOW. A TELPERION_ name, or a name that
  holds TOKEN, KEY or SECRET in any case, is refused by name.
- F-ROOT: each root must exist, be a directory, and resolve inside its declared place. The scratch must not lie inside
  a read-only root, and no root may lie inside the scratch (B-3 addendum 4 (xi)). Each entry of a path-valued name
  (PATH_VALUED: LEAN_PATH) must lie inside a declared root, by its text and again once resolved.
- F-NOBACKEND and F-SELFCHECK: a backend must exist for the platform and pass its own self-check.
Then a Plan is built from nothing: the roots, the scratch as the one writable place, and an environment of PATH (the
toolchain's bin, then the system's), HOME (the scratch), fixed LANG and TZ, and the allowed names. The backend's
result is returned as it gave it.

B-2b: a run may name one output file, `stdout_to`, a plain file name in the scratch. The backend opens it with
O_CREAT|O_EXCL|O_NOFOLLOW before the child starts and gives it to the child as its stdout (form 1). A run may also
name an output path in its argv, inside the scratch (form 2: lean's -o and -i). Either is read back only through
`read_output`, which walks the relative path one component at a time with no-follow, checks a regular file and its
size by fstat on the descriptor it opened, and returns that descriptor; otherwise F-OUTPUT with a fixed why.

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
    "F-CLOSED": "this place is closed for foreign input: {place}",          # B-2a k-3
    "F-OUTPUT": "output {name} refused: {why}",                             # B-2b
}
#: B-2b: the fixed set of F-OUTPUT's `why`.
OUTPUT_WHY: frozenset[str] = frozenset({"not a relative path", "missing", "not a regular file", "a symbolic link",
                                        "over its size limit", "unreadable"})
#: B-2a k-3: the fixed set of F-CLOSED's `place`, with no path and no interpolation (as WHAT_SET).
CLOSED_SET: frozenset[str] = frozenset({"the warm server", "the closure audit's direct mode",
                                        "the mined repository's comparator"})          # B-2c1 (P3)
#: The names a caller may ask to pass in. PATH, HOME, LANG and TZ are the door's own.
ENV_ALLOW: frozenset[str] = frozenset({"LEAN_PATH"})
#: The allowed names whose value is a list of paths (colon-separated): each entry must lie inside a declared root.
PATH_VALUED: frozenset[str] = frozenset({"LEAN_PATH"})
FIXED_ENV: dict[str, str] = {"LANG": "C.UTF-8", "TZ": "UTC"}
SYSTEM_PATH = "/usr/bin:/bin"
#: B-3: the bubblewrap executable, at a fixed path (the door reads no PATH or other variable).
BWRAP = Path("/usr/bin/bwrap")
#: B-3 (y-4): the fixed set of F-NOBACKEND's `what`, with no path and no interpolation.
WHAT_SET: frozenset[str] = frozenset({"the bubblewrap package is not installed", "none for this platform"})
_SECRET_LIKE = ("TOKEN", "KEY", "SECRET")


def kind_of(input_kind) -> InputKind:
    """B-2a k-1a (f-1): InputKind.OWN only on `is InputKind.OWN`, InputKind.FOREIGN only on `is InputKind.FOREIGN`.
    Anything else raises TypeError, a str of either value included: InputKind is a str Enum, so "foreign" equals
    FOREIGN but is not it, and a place that compared by value could send it down the open path."""
    if input_kind is InputKind.OWN:
        return InputKind.OWN
    if input_kind is InputKind.FOREIGN:
        return InputKind.FOREIGN
    raise TypeError(f"input_kind must be InputKind.OWN or InputKind.FOREIGN, got {type(input_kind)!r}")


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
    stdout_to: Path | None = None                  # B-2b form 1: the child's stdout, a file in the scratch


@dataclass(frozen=True)
class ConfinedResult:
    exit: int | None
    stdout: str
    stderr: str
    ended_by: str | None
    no_survivor: bool


def _backend_for(system: str):
    """The confinement backend for `system`, or None: bubblewrap on Linux when BWRAP exists (B-3), else None."""
    if system == "Linux" and BWRAP.exists():
        from .confine_bwrap import BwrapBackend
        return BwrapBackend()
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
        if r.path.resolve().is_relative_to(s):                    # B-3 addendum 4 (xi): the other direction
            raise ConfineRefused("F-ROOT", name=r.name, why="it lies inside the scratch")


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


def _output_refused(name, why: str) -> ConfineRefused:
    return ConfineRefused("F-OUTPUT", name=str(name), why=why)


def read_output(scratch: Path, relpath: str, max_bytes: int):
    """B-2b: open a run's output `relpath` under `scratch` for reading and return that open file (binary), or raise
    F-OUTPUT. The descriptor walk lives in confine_front.read_output (bb's door-controls ruling (2)), so this module
    still imports no os."""
    from .confine_front import read_output as walk
    return walk(scratch, relpath, max_bytes)


def run_confined(argv: Sequence[str], *, roots: Roots, scratch: Path, env_allow: Mapping[str, str], timeout: float,
                 limits: Limits, input_kind: InputKind, stdout_to: str | None) -> ConfinedResult:
    """Run `argv` in the confinement, or raise ConfineRefused. See the module's docstring for the order of checks.
    B-2b (1): `stdout_to` is required and has no default; None means the child's stdout is captured as before."""
    if input_kind is not InputKind.FOREIGN:
        raise ConfineRefused("F-OWN")
    system = platform.system()
    if system == "Darwin":
        raise ConfineRefused("F-MAC")
    env = _env(env_allow, roots, scratch)
    _check_roots(roots, scratch)
    _check_path_values(env_allow, roots)
    out = None
    if stdout_to is not None:                                          # B-2b form 1: one plain name in the scratch
        from .confine_front import output_parts
        if len(output_parts(stdout_to)) != 1:
            raise _output_refused(stdout_to, "not a relative path")
        out = scratch.resolve() / stdout_to
    backend = _backend_for(system)
    if backend is None:
        what = "the bubblewrap package is not installed" if system == "Linux" else "none for this platform"
        raise ConfineRefused("F-NOBACKEND", what=what)
    failed = backend.self_check(toolchain=roots.toolchain.path,        # B-3 addendum 10 (k-1): the plan's toolchain
                                elaborate_mb=limits.memory_mb)         # B-3 addendum 12 (2): and its memory limit
    if failed:
        raise ConfineRefused("F-SELFCHECK", part=", ".join(failed))
    plan = Plan(argv=tuple(argv), roots=roots, scratch=scratch.resolve(), env=env, timeout=timeout, limits=limits,
                stdout_to=out)
    return backend.run(plan)
