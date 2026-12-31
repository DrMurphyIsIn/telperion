"""The hypothesis registry (R2-1a a-2; arch R2_1A_A2_NOTE v0.4 698a112e on v0.3, v0.2 and v0.1; bb's FIT ec6d9aaf
with its r-1, and bb's review of a-2's RED 1430d62f, Q-1 to Q-4). L0: stdlib only.

WHERE. The registry lives inside the package, at src/telperion/hypotheses/, one folder per entry, `<NAME>/`, holding
`hypothesis.toml`, `card.md` and `checks/`. Every door reads it through the package's own resources (_root, the ONE
place), in a source checkout and in an installed copy alike; never from the current directory, an argument or an
environment variable. On main it holds no file (bb r-1): its place is absent, which reads as the registry with no
file. The entries live on their own branch until the user's word on publication.

THE DIGEST (bb's Q-1). It covers EVERY byte of EVERY file under the registry's place: the sha256 of one canonical JSON
array (UTF-8, keys sorted, no whitespace, ensure_ascii off) of {"path", "sha256"}, one per file, the path relative to
the place and "/"-separated, the sha256 of the file's bytes, sorted by path. No field can change without moving it.
load_registry refuses, before anything runs, a registry whose digest is not trust/registry_pin.REGISTRY_PIN, read at
call time. A door maps RegistryRefused to INPUT_REFUSED (10).

AN ENTRY (v0.2 1.1, v0.3 2, v0.4 2.3 and 2.5). hypothesis.toml holds name (a version suffix, `.vN`, and a new text gets
a new name, C-1), kind (LITERATURE_THEOREM or CONJECTURE), lean_text and its sha256, card_sha256, m2 (the M-2
operations), guards ({name, witness_sha256}, the witness PENDING before the Lean block), checks (the sha256 of each
check record the card names), [source] (a printed work; or, for a conjecture, a repository or a library; each with
reading_1 and reading_2), [[envs]] (one pair per trusted env, written by the Lean block: env_digest, fingerprint and
the sha256 of the card's print, the fully explicit print and the binder reading) and [[signatures]] (appended by
`sign` only). Every record sha256 names a file under the entry's checks/. card.md holds a ```lean block byte-equal
to lean_text.

WHO WRITES (v0.2 1.3, s-3). add_entry creates an entry from a draft folder; sign appends a signature; both write into
a git checkout's src/telperion/hypotheses/ only, refuse writing nothing, never write trust/ (the pin moves by hand in
the same reviewed diff) and return the text they print. The Lean block writes [[envs]] and the check commands their
records; nothing else writes the registry. The signer rule is trust/provenance's, one rule in one place (bb's Q-4).

WHAT A DOOR RESOLVES. resolve(names, env_digest) gives the prove/4 `hypotheses` object: every name an entry of the
pinned registry with a pair for that env and a signature binding its current card, text, env and fingerprint."""
from __future__ import annotations

import datetime
import hashlib
import importlib.resources
import json
import re
import tomllib
from dataclasses import dataclass
from pathlib import Path

from . import registry_pin
from .provenance import SIGNERS, hex64, signer_problem

__all__ = ["KINDS", "SIGNERS", "PRINT_OPTIONS", "PUBLISHED", "RegistryRefused", "Registry", "Entry", "read_tree",
           "load_registry", "resolve", "m2_ops", "add_entry", "sign"]

KINDS = ("LITERATURE_THEOREM", "CONJECTURE")

#: v0.4 2.3 (N-4): the two prints, fixed once. The card's print shows numeral types, coercions and binder types; the
#: record named on the card by sha256 is the fully explicit one. These option names are candidates from memory: the
#: Lean block's row (A2-28) sets each in the trusted env, and an unknown name fails it, before any card is completed.
PRINT_OPTIONS = {"card": ("pp.numericTypes", "pp.coercions", "pp.funBinderTypes"),
                 "explicit": ("pp.explicit", "pp.numericTypes", "pp.coercions", "pp.funBinderTypes")}

PUBLISHED = "this line will be published when the repository is pushed"

#: the M-2 operations a lexer pass over a Lean text finds (v0.1 1.2, v0.2 r-7): a floor; the list from the elaborated
#: term comes at the Lean block
M2_OPS = ("/", "⁻¹", "Real.log", "Real.sqrt", "∑'", "Real.rpow", "⌊⌋₊", "‖", "jacobiSym", "%")

PLACE = ("src", "telperion", "hypotheses")              # the place inside a checkout that add and sign write
_NAME = re.compile(r"[A-Z0-9][A-Z0-9.+-]*\.v[0-9]+")
_DATE = re.compile(r"[0-9]{4}-[0-9]{2}-[0-9]{2}")
_ARXIV = re.compile(r"[0-9]{4}\.[0-9]{4,5}v[0-9]+")
_COMMIT = re.compile(r"[0-9a-f]{40}")
_HOME = re.compile(r"(?:~|\$HOME|\$\{HOME\})/|/(?:Users|home)/[A-Za-z0-9._-]")
_ABSOLUTE = re.compile(r"(?:^|[\s\"'=(:,])/[A-Za-z0-9._-]+/")
_TOP = ("name", "kind", "lean_text", "lean_text_sha256", "card_sha256", "m2", "guards", "checks", "source", "envs",
        "signatures")
_PAIR = ("env_digest", "fingerprint", "elaborated_sha256", "explicit_sha256", "reading_sha256")
_SIGNATURE = ("signer", "line", "date", "card_sha256", "lean_text_sha256", "env_digest", "fingerprint")
_CONTROL_RESULTS = ("FAILS", "did not separate")


class RegistryRefused(ValueError):
    """A registry, an entry, a name or a write the registry's rules refuse (a door's INPUT_REFUSED, 10)."""


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------- the place, the files, the digest
def _root():
    """The ONE place a door reads the registry from: the package's own hypotheses/, by importlib.resources."""
    return importlib.resources.files("telperion").joinpath("hypotheses")


def _files(root: Path) -> list:
    """[(path relative to root, "/"-separated, bytes)] of every file under root, sorted by path; [] for an absent root.
    A root that is a file, or a symbolic link anywhere under it, is refused."""
    if not root.exists() and not root.is_symlink():
        return []
    if root.is_symlink() or not root.is_dir():
        raise RegistryRefused("the registry's place is not a folder")
    out = []
    for p in root.rglob("*"):
        if p.is_symlink():
            raise RegistryRefused(f"the registry holds a symbolic link: {p.relative_to(root).as_posix()}")
        if p.is_file():
            out.append((p.relative_to(root).as_posix(), p.read_bytes()))
    return sorted(out, key=lambda x: x[0])


def _digest(files: list) -> str:
    doc = [{"path": path, "sha256": _sha(data)} for path, data in files]
    return _sha(json.dumps(doc, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8"))


# ---------------------------------------------------------------- entries
@dataclass(frozen=True)
class Entry:
    name: str
    kind: str
    lean_text: str
    lean_text_sha256: str
    card_sha256: str
    card_text: str
    m2: tuple
    guards: tuple
    checks: tuple
    source: dict
    envs: tuple
    signatures: tuple
    records: dict                                    # sha256 -> (file name under checks/, bytes)


@dataclass(frozen=True)
class Registry:
    digest: str
    entries: dict

    def pairs(self) -> dict:
        """{name: [(env_digest, fingerprint)]}: what trust/provenance.check_hypotheses takes."""
        return {n: [(p["env_digest"], p["fingerprint"]) for p in e.envs] for n, e in self.entries.items()}


def _lean_block(card: str):
    m = re.search(r"```lean\n(.*?)\n```", card, re.S)
    return m.group(1) if m else None


def _strings(x):
    if isinstance(x, str):
        yield x
    elif isinstance(x, dict):
        for v in x.values():
            yield from _strings(v)
    elif isinstance(x, (list, tuple)):
        for v in x:
            yield from _strings(v)


def source_problem(kind: str, source) -> str | None:
    """Why a [source] is not a published binding for `kind` (v0.2 r-6, 1.1; row 18), or None."""
    if not isinstance(source, dict):
        return "source: no [source] table"
    for s in _strings(source):
        if _HOME.search(s) or _ABSOLUTE.search(s):
            return "source: a value holds a local path; a published source names no path of this machine"
    r1 = source.get("reading_1")
    if not (isinstance(r1, dict) and isinstance(r1.get("tool"), str) and isinstance(r1.get("lines"), str)):
        return "source: reading_1 {tool, lines} is missing"
    r2 = source.get("reading_2")
    if r2 != "PENDING" and not (isinstance(r2, dict) and set(r2) == {"sha256", "section", "result"}
                                and hex64(r2["sha256"]) and isinstance(r2["section"], str)
                                and isinstance(r2["result"], str)
                                and (r2["result"] == "AGREES" or r2["result"].startswith("DIFFERS"))):
        return "source: reading_2 is neither PENDING nor {sha256, section, result AGREES or DIFFERS: ...}"
    if "arxiv" in source or "pdf_sha256" in source:
        if not (isinstance(source.get("arxiv"), str) and _ARXIV.fullmatch(source["arxiv"])):
            return "source: a printed work needs its arXiv number and version"
        if not hex64(source.get("pdf_sha256")):
            return "source: a printed work needs its PDF's sha256"
        if not (isinstance(source.get("work"), str) and isinstance(source.get("statement"), str)
                and type(source.get("page")) is int):
            return "source: a printed work needs its work, statement and page"
        return None
    if kind == "LITERATURE_THEOREM":
        return "source: a LITERATURE_THEOREM is bound to its printed work (arxiv and pdf_sha256)"
    if "repository" in source:
        if not (isinstance(source.get("repository"), str) and isinstance(source.get("commit"), str)
                and _COMMIT.fullmatch(source["commit"]) and isinstance(source.get("file"), str)
                and hex64(source.get("file_sha256")) and isinstance(source.get("lines"), str)):
            return "source: a repository binding needs repository, commit (40 hex), file, file_sha256 and lines"
        return None
    if "library" in source:
        if not (isinstance(source.get("library"), str) and isinstance(source.get("name"), str)):
            return "source: a library binding needs library and name"
        return None
    return "source: no binding (a printed work, a repository or a library)"


def _line_problem(line) -> str | None:
    if not isinstance(line, str) or not line or "\n" in line:
        return "the line is empty or not one line"
    if len(line) > 500:
        return "the line passes 500 characters"
    if _HOME.search(line):
        return "the line holds a home path; it is published"
    return None


def _read_entry(d: Path) -> Entry:
    where = f"hypotheses/{d.name}"

    def refuse(why: str):
        raise RegistryRefused(f"{where}: {why}")

    for p in d.iterdir():
        if p.name in ("hypothesis.toml", "card.md") and p.is_file():
            continue
        if p.name == "checks" and p.is_dir():
            if any(not q.is_file() for q in p.iterdir()):
                refuse("checks/ holds a folder; it holds record files only")
            continue
        refuse(f"an unexpected file or folder: {p.name}")
    t, c = d / "hypothesis.toml", d / "card.md"
    if not t.is_file() or not c.is_file():
        refuse("hypothesis.toml and card.md are both needed")
    try:
        doc = tomllib.loads(t.read_text(encoding="utf-8"))
    except (tomllib.TOMLDecodeError, UnicodeDecodeError) as exc:
        refuse(f"hypothesis.toml is not TOML ({exc})")
    unknown = set(doc) - set(_TOP)
    if unknown:
        refuse(f"unknown keys {sorted(unknown)}")
    name = doc.get("name")
    if not isinstance(name, str) or not _NAME.fullmatch(name):
        refuse(f"the name {name!r} is not NAME.vN ([A-Z0-9.+-], a version suffix)")
    if name != d.name:
        refuse(f"the name {name!r} is not its folder's")
    if doc.get("kind") not in KINDS:
        refuse(f"the kind {doc.get('kind')!r} is not one of {list(KINDS)}")
    text = doc.get("lean_text")
    if not isinstance(text, str) or not text:
        refuse("no lean_text")
    if doc.get("lean_text_sha256") != _sha(text.encode("utf-8")):
        refuse("lean_text_sha256 is not its text's (a changed text gets a new name, C-1)")
    card_bytes = c.read_bytes()
    if doc.get("card_sha256") != _sha(card_bytes):
        refuse("card_sha256 is not card.md's")
    card = card_bytes.decode("utf-8")
    if _lean_block(card) != text:
        refuse("the card's ```lean block is not byte-equal to lean_text")
    why = source_problem(doc["kind"], doc.get("source"))
    if why:
        refuse(why)
    m2, guards, checks = doc.get("m2", []), doc.get("guards", []), doc.get("checks", [])
    if not (isinstance(m2, list) and all(isinstance(x, str) for x in m2)):
        refuse("m2 is not a list of operations")
    if not (isinstance(guards, list) and all(isinstance(g, dict) and set(g) == {"name", "witness_sha256"}
                                             and isinstance(g["name"], str)
                                             and (g["witness_sha256"] == "PENDING" or hex64(g["witness_sha256"]))
                                             for g in guards)):
        refuse("guards is not a list of {name, witness_sha256 (64 hex or PENDING)}")
    if not (isinstance(checks, list) and all(hex64(x) for x in checks)):
        refuse("checks is not a list of record sha256s")
    envs, sigs = doc.get("envs", []), doc.get("signatures", [])
    if not (isinstance(envs, list) and all(isinstance(p, dict) and set(p) == set(_PAIR)
                                           and all(hex64(p[k]) for k in _PAIR) for p in envs)):
        refuse(f"an [[envs]] pair is not exactly {list(_PAIR)}, each 64 hex (both prints are recorded, v0.4 2.3)")
    if len({p["env_digest"] for p in envs}) != len(envs):
        refuse("two [[envs]] pairs for one env")
    for s in sigs if isinstance(sigs, list) else [None]:
        if not (isinstance(s, dict) and set(s) == set(_SIGNATURE)):
            refuse(f"a [[signatures]] table is not exactly {list(_SIGNATURE)}")
        why = signer_problem(s["signer"]) or _line_problem(s["line"])
        if why:
            refuse(f"a signature: {why}")
        if not (isinstance(s["date"], str) and _DATE.fullmatch(s["date"])
                and all(hex64(s[k]) for k in ("card_sha256", "lean_text_sha256", "env_digest", "fingerprint"))):
            refuse("a signature's date or hashes are not well formed")
    records = {}
    if (d / "checks").is_dir():
        for q in sorted((d / "checks").iterdir()):
            data = q.read_bytes()
            records[_sha(data)] = (q.name, data)
    named = list(checks) + [g["witness_sha256"] for g in guards if g["witness_sha256"] != "PENDING"]
    named += [p[k] for p in envs for k in ("elaborated_sha256", "explicit_sha256", "reading_sha256")]
    for h in named:
        if h not in records:
            refuse(f"the record {h[:12]} names no file under checks/")
    return Entry(name, doc["kind"], text, doc["lean_text_sha256"], doc["card_sha256"], card, tuple(m2),
                 tuple(guards), tuple(checks), doc["source"], tuple(envs), tuple(sigs), records)


def _read(root: Path, files: list) -> Registry:
    entries = {}
    if root.is_dir():
        for p in sorted(root.iterdir()):
            if not p.is_dir():
                raise RegistryRefused(f"the registry holds a file outside any entry: {p.name}")
            e = _read_entry(p)
            entries[e.name] = e
    return Registry(_digest(files), entries)


def read_tree(root) -> Registry:
    """Every entry under `root` checked and the digest computed; NO pin check (tests, add and sign use it)."""
    root = Path(str(root))
    return _read(root, _files(root))


def load_registry() -> Registry:
    """The package's own registry (_root), refused unless its digest is the pin; no argument, current directory or
    environment variable is read."""
    root = Path(str(_root()))
    files = _files(root)
    digest, pin = _digest(files), registry_pin.REGISTRY_PIN
    if digest != pin:
        raise RegistryRefused(f"the registry's digest {digest[:12]} is not the pin {pin[:12]} "
                              f"(trust/registry_pin.py); it moves only by a reviewed diff")
    return _read(root, files)


def resolve(names, env_digest) -> dict:
    """The prove/4 `hypotheses` object for `names` at the door's env: {"registry_digest", "names": [{"name",
    "fingerprint"}]}, from load_registry(). Refused: a name that is not a registry name, an unknown name, an entry with
    no pair for this env (not elaborated there), or one no signature binds on its current card, text, env and
    fingerprint (v0.2 1.4, rows 2, 6, 17)."""
    if isinstance(names, str):
        raise RegistryRefused("the hypothesis names are a list, not one string")
    names = list(names)
    for n in names:
        if not isinstance(n, str) or not _NAME.fullmatch(n):
            raise RegistryRefused(f"{n!r} is not a registry name (names only: NAME.vN)")
    if len(set(names)) != len(names):
        raise RegistryRefused("a hypothesis name is given twice")
    if not names:
        return {"registry_digest": None, "names": []}
    reg = load_registry()
    out = []
    for n in names:
        e = reg.entries.get(n)
        if e is None:
            raise RegistryRefused(f"the hypothesis {n!r} is not in the registry")
        pair = [p for p in e.envs if p["env_digest"] == env_digest]
        if not pair:
            raise RegistryRefused(f"the hypothesis {n!r} has no pair for this env (not elaborated there)")
        fp = pair[0]["fingerprint"]
        if not any(s["card_sha256"] == e.card_sha256 and s["lean_text_sha256"] == e.lean_text_sha256
                   and s["env_digest"] == env_digest and s["fingerprint"] == fp for s in e.signatures):
            raise RegistryRefused(f"the hypothesis {n!r} is not signed on its current card, text, env and fingerprint")
        out.append({"name": n, "fingerprint": fp})
    return {"registry_digest": reg.digest, "names": out}


# ---------------------------------------------------------------- M-2 (a floor)
def m2_ops(lean_text: str) -> set:
    """The M-2 operations a lexer pass finds in `lean_text` (v0.1 1.2, r-7): a floor, never the list."""
    found = set()
    for op, rx in (("/", r"/"), ("⁻¹", r"⁻¹"), ("Real.log", r"(?<![\w.])Real\.log(?![\w])"),
                   ("Real.sqrt", r"(?<![\w.])Real\.sqrt(?![\w])|√"), ("∑'", r"∑'"),
                   ("Real.rpow", r"(?<![\w.])Real\.rpow(?![\w])"), ("⌊⌋₊", r"⌋₊"), ("‖", r"‖"),
                   ("jacobiSym", r"(?<![\w.])jacobiSym(?![\w])"), ("%", r"%")):
        if re.search(rx, lean_text):
            found.add(op)
    return found


# ---------------------------------------------------------------- add and sign: into a checkout only (s-3)
def _place(root) -> Path:
    root = Path(root)
    if not (root / ".git").exists():
        raise RegistryRefused(f"{root.name}: not a git checkout; add and sign write into a checkout of the "
                              f"repository, never into an installed copy (s-3)")
    return root.joinpath(*PLACE)


def _toml_str(s: str) -> str:
    out = []
    for ch in s:
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\t":
            out.append("\\t")
        elif ord(ch) < 0x20 or ord(ch) == 0x7F:
            out.append(f"\\u{ord(ch):04x}")
        else:
            out.append(ch)
    return '"' + "".join(out) + '"'


def _toml_val(v) -> str:
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, str):
        return _toml_str(v)
    if isinstance(v, (list, tuple)):
        return "[" + ", ".join(_toml_val(x) for x in v) + "]"
    if isinstance(v, dict):
        return "{ " + ", ".join(f"{k} = {_toml_val(x)}" for k, x in v.items()) + " }"
    raise RegistryRefused(f"a value of type {type(v).__name__} has no TOML form here")


def _table(name: str, fields: dict, array: bool = False) -> str:
    head = f"[[{name}]]" if array else f"[{name}]"
    return "\n" + head + "\n" + "".join(f"{k} = {_toml_val(v)}\n" for k, v in fields.items())


def add_entry(root, draft_dir) -> str:
    """`telperion hypothesis add`: an unelaborated, unsigned entry from a draft folder (hypothesis.toml with name, kind,
    lean_text, m2, guards, checks and [source]; card.md), into the checkout's src/telperion/hypotheses/. Refused,
    writing nothing: not a checkout; a draft carrying [[envs]] or [[signatures]] (the Lean block and sign write those);
    a known name, or a known text under any name (C-1); a source that is not a published binding (row 18)."""
    place = _place(root)
    d = Path(draft_dir)
    try:
        doc = tomllib.loads((d / "hypothesis.toml").read_text(encoding="utf-8"))
        card = (d / "card.md").read_bytes()
    except (OSError, tomllib.TOMLDecodeError, UnicodeDecodeError) as exc:
        raise RegistryRefused(f"the draft is not readable ({exc})") from None
    if "envs" in doc or "signatures" in doc:
        raise RegistryRefused("the draft carries [[envs]] or [[signatures]]: the Lean block writes the pairs and "
                              "sign the signatures, never add")
    unknown = set(doc) - {"name", "kind", "lean_text", "m2", "guards", "checks", "source"}
    if unknown:
        raise RegistryRefused(f"the draft's unknown keys {sorted(unknown)}")
    name, kind, text = doc.get("name"), doc.get("kind"), doc.get("lean_text")
    if not isinstance(name, str) or not _NAME.fullmatch(name):
        raise RegistryRefused(f"the name {name!r} is not NAME.vN")
    if kind not in KINDS:
        raise RegistryRefused(f"the kind {kind!r} is not one of {list(KINDS)}")
    if not isinstance(text, str) or not text or _lean_block(card.decode("utf-8", "replace")) != text:
        raise RegistryRefused("the draft's card has no ```lean block byte-equal to its lean_text")
    why = source_problem(kind, doc.get("source"))
    if why:
        raise RegistryRefused(why)
    text_sha = _sha(text.encode("utf-8"))
    for other in read_tree(place).entries.values():
        if other.name == name:
            raise RegistryRefused(f"the name {name!r} is the entry {other.name!r}; a change gets a new name (C-1)")
        if other.lean_text_sha256 == text_sha:
            raise RegistryRefused(f"this text is the entry {other.name!r}'s already")
    entry = {"name": name, "kind": kind, "lean_text": text, "lean_text_sha256": text_sha, "card_sha256": _sha(card),
             "m2": list(doc.get("m2", [])), "guards": list(doc.get("guards", [])),
             "checks": list(doc.get("checks", []))}
    body = "".join(f"{k} = {_toml_val(v)}\n" for k, v in entry.items()) + _table("source", doc["source"])
    target = place / name
    target.mkdir(parents=True, exist_ok=False)
    (target / "card.md").write_bytes(card)
    (target / "hypothesis.toml").write_text(body, encoding="utf-8")
    digest = read_tree(place).digest
    return (f"added {name} ({kind}): lean_text_sha256 {text_sha}, card_sha256 {entry['card_sha256']}; not elaborated, "
            f"not signed\nthe registry digest is now {digest}; trust/registry_pin.py moves to it in the same reviewed "
            f"diff\n")


def _complete_problem(e: Entry, pair: dict) -> str | None:
    """Why `e`'s card is not COMPLETE for `pair`'s env (v0.2 2.1; v0.4 2.3, 2.5; rows 7, 14, 19, 20, A2-27)."""
    card = e.card_text
    r2 = e.source.get("reading_2")
    if not (isinstance(r2, dict) and r2.get("result") == "AGREES"):
        return "the second reading does not AGREE (PENDING, or a display whose readings differ, is not signed)"
    for g in e.guards:
        if g["witness_sha256"] == "PENDING" or g["witness_sha256"] not in card:
            return f"the guard {g['name']} has no recorded witness named on the card"
    missing = sorted(m2_ops(e.lean_text) - set(e.m2))
    if missing:
        return f"the M-2 list lacks {missing}, which a lexer pass finds in the text"
    for op in e.m2:
        if f"`{op}`" not in card:
            return f"the card shows no M-2 row for `{op}`"
    for h in e.checks:
        if h not in card:
            return f"the card does not name the check record {h[:12]}"
    first = e.records[pair["elaborated_sha256"]][1].decode("utf-8", "replace")
    if first not in card:
        return "the card does not quote the first print (the card's print, v0.4 2.3)"
    if pair["explicit_sha256"] not in card:
        return "the card does not name the explicit print by its sha256 (v0.4 2.3)"
    for h in e.checks:
        try:
            rec = json.loads(e.records[h][1])
        except ValueError:
            continue
        for c in (rec.get("controls") or []) if isinstance(rec, dict) else []:
            nm = c.get("name") if isinstance(c, dict) else None
            res = c.get("result") if isinstance(c, dict) else None
            if res not in _CONTROL_RESULTS:
                return f"the control {nm!r} gives {res!r}, not FAILS or 'did not separate'"
            if res == "did not separate":
                rng = c.get("range")
                if not isinstance(rng, str) or not rng:
                    return f"the control {nm!r} did not separate and records no range (v0.4 2.5)"
                if rng not in card:
                    return f"the control {nm!r} did not separate and the card does not state its range"
                if c.get("sentence") and c["sentence"] not in card:
                    return f"the control {nm!r} did not separate and the card does not carry its sentence"
    for marker in ("PENDING", "NOT_ELABORATED"):
        if marker in card:
            return f"the card still holds {marker}"
    return None


def _verdicts(e: Entry) -> list:
    out = []
    for h in e.checks:
        fname, data = e.records[h]
        try:
            rec = json.loads(data)
        except ValueError:
            rec = None
        if isinstance(rec, dict) and isinstance(rec.get("controls"), list):
            said = "; ".join(f"{c.get('name')}: {c.get('result')}" for c in rec["controls"] if isinstance(c, dict))
        elif isinstance(rec, dict) and "result" in rec:
            said = str(rec["result"])
        else:
            said = "a record with no result field"
        out.append(f"  checks/{fname} ({h[:12]}): {said}")
    return out


def sign(root, name, *, signer, line, env_digest, date=None) -> str:
    """`telperion hypothesis sign`: append ONE signature binding the entry's current card, text, env digest and that
    env's fingerprint (v0.2 2.2, r-2, r-5). Refused, writing nothing: not a checkout; an unknown name; a signer that
    is not the one in trust/provenance.SIGNERS (D-c); a line that is empty, over 500 characters or holds a home path;
    no pair for the env (not elaborated there); a card that is not COMPLETE. It opens no file outside the checkout
    (r-3) and prints what it binds, the elaborated statement, the check records' verdicts and that the line is public."""
    place = _place(root)
    reg = read_tree(place)
    e = reg.entries.get(name)
    if e is None:
        raise RegistryRefused(f"the hypothesis {name!r} is not in this checkout's registry")
    why = signer_problem(signer) or _line_problem(line)
    if why:
        raise RegistryRefused(why)
    date = date or datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d")
    if not _DATE.fullmatch(date) or not hex64(env_digest):
        raise RegistryRefused("the date is not YYYY-MM-DD or the env digest is not 64 hex")
    pair = [p for p in e.envs if p["env_digest"] == env_digest]
    if not pair:
        raise RegistryRefused(f"{name} has no [[envs]] pair for env {env_digest[:12]}: not elaborated there; nothing "
                              f"is signed before the Lean block (r-2)")
    pair = pair[0]
    why = _complete_problem(e, pair)
    if why:
        raise RegistryRefused(f"{name}: the card is not COMPLETE: {why}")
    fields = {"signer": signer, "line": line, "date": date, "card_sha256": e.card_sha256,
              "lean_text_sha256": e.lean_text_sha256, "env_digest": env_digest, "fingerprint": pair["fingerprint"]}
    t = place / name / "hypothesis.toml"
    with open(t, "a", encoding="utf-8") as fh:                 # append only: a signature is never edited
        fh.write(_table("signatures", fields, array=True))
    digest = read_tree(place).digest
    first = e.records[pair["elaborated_sha256"]][1].decode("utf-8", "replace")
    return "\n".join([f"signed {name} as {signer}, binding:",
                      f"  card_sha256 {e.card_sha256}", f"  lean_text_sha256 {e.lean_text_sha256}",
                      f"  env_digest {env_digest}", f"  fingerprint {pair['fingerprint']}",
                      "the elaborated statement (the card's print):", first.rstrip("\n"),
                      "the check records:", *_verdicts(e),
                      f"{PUBLISHED}: {line}",
                      f"the registry digest is now {digest}; trust/registry_pin.py moves to it in the same reviewed "
                      f"diff"]) + "\n"
