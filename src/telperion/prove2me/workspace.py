"""$HOME/prove2me_workspace management: layout, scratch Lean projects pinned
to the PLATFORM toolchain (never Telperion's own v4.32.0), and lift stubs.

The scratch project is where an attempt's emitted Lean is compiled BEFORE any
submission (invariant I1).  The lift keeps the milestone's formal_statement
VERBATIM, as DATA, in formal_statement.txt beside the stub (byte for byte, so
faithfulness is reviewable); the stub reads it and quotes none of it.

Round One, the lift item (F-1; bb's class of the evaluation sweep, (b), and its RED read r-1..r-4): a lift's name
and milestone id are accepted only by full match of NAME_FORM, and the lift's folder only as a real, direct child of
attempts/ (not a symbolic link), checked before anything is fetched or written and again by the attempt before it
loads family.py. Text nobody on this machine wrote (the platform's statement) is never written as Python source.
"""
from __future__ import annotations

import os
import re
import shutil
import subprocess
from pathlib import Path

#: The form of a lift's name and of a milestone id: ASCII letters, digits, underscore and hyphen; no leading hyphen;
#: at most FORM_MAX characters. Matched whole (fullmatch), so no newline or other character slips through.
FORM_MAX = 64
NAME_FORM = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_-]{0,%d}" % (FORM_MAX - 1), re.ASCII)
FORM_TEXT = f"ASCII letters, digits, underscore and hyphen, at most {FORM_MAX} characters, no leading hyphen"
#: r-1: a refused value is shown by its repr cut at REPR_MAX characters, with its full length.
REPR_MAX = 200
#: r-3: the data file that holds the platform's statement; a fixed name, never built from foreign text.
STATEMENT_FILE = "formal_statement.txt"


class LiftRefused(ValueError):
    """A lift's name, milestone id or folder refused (the doors print it as INPUT_REFUSED, exit 10)."""


#: The flags of the lift's two creates (WORD R1C-C59): created, never opened if already there, never through a link.
#: O_CREAT | O_EXCL fails with EEXIST if the path exists, as a file or as a link (POSIX: the last component is not
#: followed); O_NOFOLLOW says the same where the platform has it. The check IS the create, so no check can be split
#: from its write.
CREATE_FLAGS = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_BINARY", 0)


def _create_new(path: Path, data: bytes) -> None:
    """Create `path` and write `data` through the one descriptor; FileExistsError if anything is at `path`."""
    fd = os.open(path, CREATE_FLAGS, 0o644)
    with os.fdopen(fd, "wb") as fh:
        fh.write(data)


def shown(value) -> str:
    """r-1: the value's repr, cut at REPR_MAX characters with the full length given when longer."""
    r = repr(value)
    if len(r) <= REPR_MAX:
        return r
    n = len(value) if isinstance(value, str) else len(r)
    return f"{r[:REPR_MAX]}... ({n} characters)"


def check_form(what: str, value) -> str:
    """`value` if it is a str of NAME_FORM, else LiftRefused `the <what> <shown value>: not of the form (...)`."""
    if not isinstance(value, str) or not NAME_FORM.fullmatch(value):
        raise LiftRefused(f"the {what} {shown(value)}: not of the form ({FORM_TEXT})")
    return value

# Seed lake-manifest.json from this path when present; avoids a full
# `lake update` on first build (slow, requires network).
# Depth: workspace.py -> prove2me/ -> telperion/ -> src/ -> <repo root> -> examples/
_BUNDLED_MANIFEST = (
    Path(__file__).parents[3] / "examples" / "prove2me_compat" / "lean" / "lake-manifest.json"
)

# From the platform workspace probe (examples/prove2me_compat/README.md).
PLATFORM_TOOLCHAIN = "leanprover/lean4:v4.33.1"
PLATFORM_MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"

_LAKEFILE = """name = "{name}"
defaultTargets = ["{name}"]

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "{mathlib_rev}"

[[lean_lib]]
name = "{name}"
"""

_LIFT_STUB = '''"""Lift of prove2.me milestone {milestone_id} -> Telperion family.

FORMAL STATEMENT: verbatim from the platform, byte for byte, in the data file
formal_statement.txt beside this file; FORMAL_STATEMENT below reads it. The
kernel checks our theorem against THAT text; keep the file untouched for
faithfulness review. Nothing of it is quoted here.

Fill in: symbols, grid (often a single point), target/equation, validation().
A wrong lift fails certify() or the local build -- it cannot reach the platform.
"""
from pathlib import Path

import sympy as sp

from telperion import GridSpec, InequalityFamily
from telperion.emit import DirectPolyaEmitter
from telperion.workflow import ValidationReport

# telperion must already be importable (the `telperion p2m` CLI process provides it)

MILESTONE_ID = "{milestone_id}"
# The platform's text, read as bytes (no newline translation) from the data file the lift wrote beside this file.
FORMAL_STATEMENT = Path(__file__).with_name("formal_statement.txt").read_bytes().decode("utf-8")
# Lean proof of the VERBATIM formal statement; may reference the emitted
# theorems above it.  Replace "by positivity" with the actual tactic/term.
PROOF_BODY = "by positivity"

EMITTERS = [DirectPolyaEmitter()]


def family() -> InequalityFamily:
    x = sp.Symbol("x", nonnegative=True)
    return InequalityFamily(
        name="{name}",
        symbols=(x,),
        grid=GridSpec([("i", [0])]),
        lean_name=lambda pt: "solution",
        target=lambda pt: x - x,   # REPLACE with the lifted inequality
    )


def validation() -> ValidationReport:
    return ValidationReport.from_asserts([
        ("replace-with-exact-rational-spot-checks", lambda: None),
    ])
'''


class Workspace:
    def __init__(self, root: Path | None = None):
        self.root = Path(root) if root else Path.home() / "prove2me_workspace"

    def ensure_layout(self) -> None:
        for d in ("Definitions", "Theorems", "Solutions", "attempts"):
            (self.root / d).mkdir(parents=True, exist_ok=True)
        gi = self.root / ".gitignore"
        required_entries = ["credentials.json", "telperion_tokens.json", ".lake/", "__pycache__/"]
        existing_lines = set()
        if gi.exists():
            existing_lines = set(ln.strip() for ln in gi.read_text().splitlines() if ln.strip())
        new_entries = [ln for ln in required_entries if ln not in existing_lines]
        if new_entries:
            content = (gi.read_text() if gi.exists() else "")
            if content and not content.endswith("\n"):
                content += "\n"
            content += "\n".join(new_entries) + "\n"
            gi.write_text(content)

    def sync_official(self, repo_url: str) -> None:
        """Clone or pull the official platform workspace repo into root."""
        if (self.root / ".git").exists():
            subprocess.run(["git", "-C", str(self.root), "pull", "--ff-only"],
                           check=True)
        else:
            self.root.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["git", "clone", repo_url, str(self.root)], check=True)
        self.ensure_layout()

    def scratch_project(self, name: str, toolchain: str = PLATFORM_TOOLCHAIN,
                        mathlib_rev: str = PLATFORM_MATHLIB_REV,
                        _manifest_source: Path | None = None) -> Path:
        if not name.isidentifier():
            raise ValueError(f"scratch project name must be an identifier: {name!r}")
        proj = self.root / "attempts" / name / "lean"
        # emitted solution module goes to <proj>/<name>/<name>.lean (imported by the root file)
        (proj / name).mkdir(parents=True, exist_ok=True)
        (proj / "lean-toolchain").write_text(toolchain + "\n")
        (proj / "lakefile.toml").write_text(
            _LAKEFILE.format(name=name, mathlib_rev=mathlib_rev))
        (proj / f"{name}.lean").write_text(f"import {name}.{name}\n")
        # Seed lake-manifest.json from the bundled example to skip `lake update`
        # on first build (slow, requires network).  Falls back to `lake update`
        # automatically if absent (live system without bundled manifest).
        manifest_src = _manifest_source if _manifest_source is not None else _BUNDLED_MANIFEST
        dest_manifest = proj / "lake-manifest.json"
        if not dest_manifest.exists() and manifest_src.exists():
            shutil.copy2(manifest_src, dest_manifest)
        return proj

    def attempt_dir(self, name: str) -> Path:
        """The lift's folder attempts/<name>, for the lift and for the attempt (f-1, r-4). `name` must be of
        NAME_FORM, which holds no separator and is never "." or "..", so the folder is a direct child of attempts/ by
        construction; and the folder, if it is there, must not be a symbolic link (checked on the file system, so a
        link that points elsewhere, even back inside attempts/, is refused). LiftRefused otherwise. Nothing is
        created or read beyond these checks."""
        check_form("name", name)
        self.check_attempts()
        d = self.root / "attempts" / name
        if d.is_symlink():
            raise LiftRefused(f"the name {shown(name)}: attempts/{name} is a symbolic link; a lift's folder must be "
                              "a real folder directly inside attempts/")
        return d

    def check_attempts(self) -> None:
        """Q-1 (bb's ruling): one lstat of attempts/ itself; LiftRefused if it is a symbolic link. Run at the lift and
        at the attempt before anything is written or loaded. The workspace root's own path is the person's choice on
        this machine and is not checked."""
        if (self.root / "attempts").is_symlink():
            raise LiftRefused(f"the workspace {shown(str(self.root))}: attempts/ is a symbolic link; a lift's folders "
                              "must be real folders in the workspace's own attempts/")

    def scaffold_lift(self, milestone_id: str, formal_statement: str,
                      name: str) -> Path:
        """Write attempts/<name>/family.py and, beside it, the platform's statement as DATA in STATEMENT_FILE (bytes,
        UTF-8, no newline translation). The id and the name must be of NAME_FORM and the folder pass attempt_dir's
        checks (LiftRefused, before anything is written); the stub holds no text of the statement (f-2)."""
        check_form("milestone id", milestone_id)
        if not isinstance(formal_statement, str):
            raise LiftRefused(f"the statement: a str is needed, not a {type(formal_statement).__name__}")
        d = self.attempt_dir(name)
        fam = d / "family.py"
        if fam.exists() or fam.is_symlink():
            raise FileExistsError(
                f"lift already exists at {fam}; delete it or choose a different "
                f"--name to start fresh"
            )
        d.mkdir(parents=True, exist_ok=True)
        self.attempt_dir(name)                      # r-4: again, now that the folder exists
        # WORD R1C-C59: each file CREATED, exclusively and never through a link; the data file first. If family.py's
        # create then fails, the data file alone remains (nothing is deleted by path), and the attempt refuses the
        # folder as an incomplete lift.
        try:
            _create_new(d / STATEMENT_FILE, formal_statement.encode("utf-8"))
        except FileExistsError:
            raise LiftRefused(f"the name {shown(name)}: attempts/{name}/{STATEMENT_FILE} is already there (a file or a "
                              "symbolic link); a lift never overwrites it or writes through a link: lift under a new "
                              "name") from None
        try:
            _create_new(fam, _LIFT_STUB.format(milestone_id=milestone_id, name=name).encode("utf-8"))
        except FileExistsError:
            raise LiftRefused(f"the name {shown(name)}: attempts/{name}/family.py appeared during the lift (a file or "
                              f"a symbolic link) and was not written; {STATEMENT_FILE} is left, and the attempt "
                              "refuses this folder") from None
        return fam
