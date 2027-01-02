"""B-2b (P7): build a FOREIGN campaign's modules with the pinned lean, one confined run per module, with no lake.

No lakefile is read. The modules are found from their own `import` lines, read through `confine.read_output` (one
component at a time, no-follow, a regular file under its size limit), by a bounded parser:
- a module file over MODULE_FILE_MAX_BYTES, or more than MODULE_COUNT_MAX local modules, is refused;
- a name that is not a plain dotted Lean name (`..`, guillemets, an empty part) is refused;
- a symbolic link or a non-regular file on a module's path is refused;
- an import cycle is refused;
- an import that is neither a local module nor an .olean in the pinned env (its package build dirs, then the
  toolchain's lib/lean) is refused.

Each module is then built in import order: its source bytes, exactly as parsed, are written into a fresh scratch, and
the pinned lean compiles them there with -o and -i inside that scratch (form 2). The outputs are read back through
read_output and written into the caller's build dir, which must be new and must not lie under the project. Every later
module sees the build dir as a read-only root and on its LEAN_PATH. The project's own .lake/build is never on it.
"""
from __future__ import annotations

import os
import re
import tempfile
from pathlib import Path

from .. import confine as C
from ..trust.lexer import strip_lean_comments
from ..verify import BUILD_LIMITS, BUILD_TIMEOUT, _foreign_setup

#: The limits of the import parser: a campaign's own modules, which are small and few (bb, B-2b RED review (3)).
MODULE_FILE_MAX_BYTES = 4 * 1024 * 1024
MODULE_COUNT_MAX = 4096

#: The fixed set of ForeignBuildRefused's `why`.
BUILD_WHY: frozenset[str] = frozenset({
    "a module file is over its size limit", "more modules than the count limit", "not a plain module name",
    "a symbolic link", "not a regular file", "unreadable", "an import cycle", "an unknown import",
    "the build dir is not new", "the build dir lies under the project",
})
_PART = r"[A-Za-z_][A-Za-z0-9_']*"
_NAME = re.compile(rf"{_PART}(\.{_PART})*")
_HEADER_WORDS = frozenset({"module", "prelude"})
_IMPORT_MODIFIERS = frozenset({"public", "meta", "private"})


class ForeignBuildRefused(ValueError):
    """A FOREIGN campaign the builder will not build. `why` is from BUILD_WHY; `module` names where, if anywhere."""

    def __init__(self, why: str, module: str = ""):
        if why not in BUILD_WHY:                          # bb's nit: an `if`, so -O cannot remove it
            raise ValueError(f"not a fixed why: {why!r}")
        self.why, self.module = why, module
        super().__init__(f"foreign build refused: {why}" + (f" ({module})" if module else ""))


class ForeignBuildFailed(RuntimeError):
    """A module did not build (a nonzero exit, or the confinement ended it). Not a refusal: a failing result."""

    def __init__(self, module: str, detail: str):
        self.module, self.detail = module, detail
        super().__init__(f"module {module} did not build: {detail}")


def _relpath(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def _read_module(lean_dir: Path, module: str) -> bytes | None:
    """The module's source bytes, or None when it has no file under `lean_dir` (so it may be external)."""
    try:
        with C.read_output(lean_dir, _relpath(module), MODULE_FILE_MAX_BYTES) as f:
            return f.read(MODULE_FILE_MAX_BYTES + 1)
    except C.ConfineRefused as exc:
        why = exc.reason.rsplit(": ", 1)[1]
        if why == "missing":
            return None
        raise ForeignBuildRefused({"over its size limit": "a module file is over its size limit",
                                   "a symbolic link": "a symbolic link",
                                   "not a regular file": "not a regular file"}.get(why, "unreadable"),
                                  module) from None


def _imports(text: str, module: str) -> list[str]:
    """The header's imports: `module`/`prelude`, then `[public|meta|private] import [all] <name>` repeated; the
    header ends at the first other token."""
    toks = strip_lean_comments(text).split()
    out, i = [], 0
    while i < len(toks) and toks[i] in _HEADER_WORDS:
        i += 1
    while i < len(toks):
        j = i
        while j < len(toks) and toks[j] in _IMPORT_MODIFIERS:
            j += 1
        if j >= len(toks) or toks[j] != "import":
            break
        j += 1
        if j < len(toks) and toks[j] == "all":
            j += 1
        if j >= len(toks) or not _NAME.fullmatch(toks[j]):
            raise ForeignBuildRefused("not a plain module name", module)
        out.append(toks[j])
        i = j + 1
    return out


def _external(module: str, search: list[Path]) -> bool:
    rel = module.replace(".", "/") + ".olean"
    return any((d / rel).is_file() for d in search)


def _search_dirs(pinned) -> list[Path]:
    own = os.path.realpath(Path(pinned.root) / ".lake" / "build" / "lib" / "lean")
    return [Path(e) for e in pinned.entries if e != own]


def module_order(lean_dir, root_module: str, *, env_dir) -> list[str]:
    """The local modules of `root_module`'s import closure under `lean_dir`, dependencies first."""
    return [m for m, _data in _parsed_order(lean_dir, root_module, env_dir=env_dir)]


def _parsed_order(lean_dir, root_module: str, *, env_dir) -> list[tuple[str, bytes]]:
    """module_order, with each module's source bytes as read once and parsed (bb f-1): the build writes these same
    bytes and never reads a module again."""
    lean_dir = Path(lean_dir)
    if not _NAME.fullmatch(root_module):
        raise ForeignBuildRefused("not a plain module name", root_module)
    pinned, _roots, _env = _foreign_setup(env_dir)
    search = _search_dirs(pinned) + [Path(pinned.libdir)]
    order: list[tuple[str, bytes]] = []
    state: dict[str, str] = {}                       # "open" on the stack, "done" once placed

    def visit(m: str) -> None:
        if state.get(m) == "done":
            return
        if state.get(m) == "open":
            raise ForeignBuildRefused("an import cycle", m)
        data = _read_module(lean_dir, m)
        if data is None:
            if m != root_module and _external(m, search):
                state[m] = "done"
                return
            raise ForeignBuildRefused("an unknown import", m)
        state[m] = "open"
        if sum(1 for v in state.values() if v == "open") + len(order) > MODULE_COUNT_MAX:
            raise ForeignBuildRefused("more modules than the count limit", m)
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError:
            raise ForeignBuildRefused("unreadable", m) from None
        for dep in _imports(text, m):
            visit(dep)
        state[m] = "done"
        order.append((m, data))

    visit(root_module)
    return order


def copy_closure(src_dir, lean_dir, root_module: str, text: str) -> list[str]:
    """B-2c2 (w-1): a private module tree for build_foreign. `text` is written as `root_module` under the new
    `lean_dir`, and every module of its local import closure that has a file under `src_dir` is copied to the same
    relative path, its bytes read once by _read_module (read_output: no-follow, a regular file, under its size
    limit) and parsed by the same _imports. A module with no file under `src_dir` is left for build_foreign's own
    parse, which finds it in the pinned env or refuses it. Returns the modules copied, the root first."""
    src_dir, lean_dir = Path(src_dir), Path(lean_dir)
    if not _NAME.fullmatch(root_module):
        raise ForeignBuildRefused("not a plain module name", root_module)
    lean_dir.mkdir(mode=0o700, parents=True)
    data = text.encode("utf-8")
    if len(data) > MODULE_FILE_MAX_BYTES:
        raise ForeignBuildRefused("a module file is over its size limit", root_module)
    copied: list[str] = []
    todo: list[tuple[str, bytes]] = [(root_module, data)]
    seen = {root_module}
    while todo:
        m, raw = todo.pop(0)
        dest = lean_dir / _relpath(m)
        dest.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        dest.write_bytes(raw)
        copied.append(m)
        if len(copied) > MODULE_COUNT_MAX:
            raise ForeignBuildRefused("more modules than the count limit", m)
        try:
            deps = _imports(raw.decode("utf-8"), m)
        except UnicodeDecodeError:
            raise ForeignBuildRefused("unreadable", m) from None
        for dep in deps:
            if dep in seen:
                continue
            seen.add(dep)
            got = _read_module(src_dir, dep)
            if got is not None:
                todo.append((dep, got))
    return copied


def build_foreign(lean_dir, root_module: str, *, env_dir, build_dir) -> list[str]:
    """Build `root_module` and its local closure into `build_dir` (see the module's docstring). Returns the modules
    built, in order. Raises ForeignBuildRefused, ForeignBuildFailed, ForeignEnvRefused or ConfineRefused."""
    lean_dir, build_dir = Path(lean_dir), Path(build_dir)
    if build_dir.exists():
        raise ForeignBuildRefused("the build dir is not new")
    if build_dir.resolve().is_relative_to(lean_dir.resolve()):
        raise ForeignBuildRefused("the build dir lies under the project")
    order = _parsed_order(lean_dir, root_module, env_dir=env_dir)
    pinned, roots, _env = _foreign_setup(env_dir)
    build_dir.mkdir(mode=0o700, parents=True)
    build = C.Root("build", build_dir.resolve(), build_dir.resolve())
    roots = C.Roots(toolchain=roots.toolchain, env=roots.env, project=C.Root("project", lean_dir, lean_dir),
                    system=(*roots.system, build))
    lean_path = ":".join([*(str(d) for d in _search_dirs(pinned)), str(build.path)])
    cap = BUILD_LIMITS.file_mb * 1024 * 1024
    for m, data in order:
        rel = m.replace(".", "/")
        with tempfile.TemporaryDirectory(prefix="telperion_fbuild_") as d:
            scratch = Path(d).resolve()
            src = scratch / "src" / (rel + ".lean")
            src.parent.mkdir(parents=True)
            src.write_bytes(data)
            (scratch / "out" / rel).parent.mkdir(parents=True, exist_ok=True)
            olean, ilean = scratch / "out" / (rel + ".olean"), scratch / "out" / (rel + ".ilean")
            r = C.run_confined([pinned.lean, "-R", str(scratch / "src"), "-o", str(olean), "-i", str(ilean),
                                str(src)], roots=roots, scratch=scratch, env_allow={"LEAN_PATH": lean_path},
                               timeout=float(BUILD_TIMEOUT), limits=BUILD_LIMITS, input_kind=C.InputKind.FOREIGN,
                               stdout_to=None)
            if r.exit != 0 or r.ended_by is not None:
                tail = " ".join(((r.stderr or "") + (r.stdout or "")).split())[-400:]
                raise ForeignBuildFailed(m, f"exit {r.exit}, ended by {r.ended_by}: {tail}")
            if not r.no_survivor:                         # bb f-2: read back only from a run that left none
                raise ForeignBuildFailed(m, "a process survived the run")
            dest = build_dir / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            for suffix in (".olean", ".ilean"):
                with C.read_output(scratch, f"out/{rel}{suffix}", cap) as f:
                    (dest.parent / (dest.name + suffix)).write_bytes(f.read(cap + 1))
    return [m for m, _data in order]
