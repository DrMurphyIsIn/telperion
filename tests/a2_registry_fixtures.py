"""R2-1a a-2 RED: fixture registries for the a-2 rows (arch R2_1A_A2_NOTE v0.4 698a112e, a delta on v0.3 c139d9d5,
v0.2 e051716f and v0.1 10780654; bb's FIT ec6d9aaf with its r-1). Generic entries only: none of the round's own
cards and no number of entry 7. Those cards are a separate commit of the a-2 branch, named in the plan tree by md5.

THE FORMAT THE ROWS ASSUME (v0.2 1.1, v0.3 2, v0.4 2.3 and 2.5; the code step follows it, or bb's read of RED
changes it). A registry root holds one directory per entry, `<NAME>/`, with `hypothesis.toml`, `card.md` and
`checks/`. hypothesis.toml:
- name, kind, lean_text, lean_text_sha256, card_sha256;
- m2: the M-2 table's operations (v0.1 1.2, r-7: a floor until the Lean block);
- guards: [{name, witness_sha256}], the witness "PENDING" until the Lean block records it (v0.2 4.7, r-8);
- checks: [sha256, ...], the check records the card names (v0.2 2.1, item 11);
- [source]: a printed work (work, arxiv, pdf_sha256, statement, page), or for a CONJECTURE a repository (repository,
  commit, file, file_sha256, lines) or a library (library, name); every source has reading_1 {tool, lines} and
  reading_2, "PENDING" or {sha256, section, result} (v0.3 2);
- [[envs]]: env_digest, fingerprint, elaborated_sha256 (the card's print), explicit_sha256 (the fully explicit print,
  v0.4 2.3), reading_sha256 (the binder reading);
- [[signatures]]: signer, line, date, card_sha256, lean_text_sha256, env_digest, fingerprint.
Every record sha256 names a file under the entry's checks/ by its content's sha256. card.md holds a ```lean block
byte-equal to lean_text. A card is COMPLETE (v0.2 2.1) for an env when: that env has a pair; the card quotes the
pair's first print (the text of the file elaborated_sha256 names) and names its explicit_sha256; it names every
checks sha256 and every guard's witness sha256 (no witness PENDING); it shows every m2 operation in backticks; it
holds neither PENDING nor NOT_ELABORATED; reading_2's result is AGREES; and every transcription control that "did not
separate" carries its range, with the range (and the control's sentence, if it has one) on the card (v0.4 2.5).

THE REGISTRY DIGEST (bb's Q-1 on RED, 1430d62f, in place of v0.2 1.4's list of fields): it covers EVERY byte of
EVERY file under the registry root. It is the sha256 of one canonical JSON array (UTF-8, keys sorted, no whitespace,
ensure_ascii off) of {"path", "sha256"}, one per file: the path relative to the root, "/"-separated, and the sha256 of
the file's bytes; sorted by path. A root with no file, or no root, is "[]". So main's EMPTY registry holds no file at
all: its place is absent from the repository (git keeps no empty folder), and the loader reads an absent place as the
registry with no file. `digest_of` computes it here, apart from the code; `field_digest` is v0.2 1.4's list of fields,
kept only to show what that list missed."""
from __future__ import annotations

import contextlib
import hashlib
import io
import json
import os
import pathlib
import subprocess
import tomllib
from dataclasses import dataclass, field
from pathlib import Path

ENV_A, ENV_B = "a" * 64, "b" * 64
FP_A, FP_B = "c" * 64, "d" * 64
CONJ, LIT, LIT2 = "TEST-CONJ.v1", "TEST-LIT.v1", "TEST-LIT.v2"
CONJ_TEXT = "∀ n : ℕ, n + 0 = n"
LIT_TEXT = "(∀ n : ℕ, n + 0 = n) → ∀ x : ℝ, 1 < x → 0 < Real.log x / x"
LIT2_TEXT = "(∀ n : ℕ, n + 0 = n) → ∀ x : ℝ, 1 < x → 0 < Real.log x"
DEFAULT_M2 = {CONJ_TEXT: [], LIT_TEXT: ["/", "Real.log"], LIT2_TEXT: ["Real.log"]}
SIGNER, LINE, DATE = "role:user", "read the card in full", "2026-01-01"
PUBLISHED = "this line will be published when the repository is pushed"
EMPTY_HEX = "4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945"   # sha256 of "[]"
HYP = Path("src") / "telperion" / "hypotheses"
AGREES = {"sha256": "8" * 64, "section": "1", "result": "AGREES"}
READING_1 = {"tool": "pdftotext -layout, and the rendered page", "lines": "1-2"}


def sha(data) -> str:
    return hashlib.sha256(data if isinstance(data, bytes) else data.encode("utf-8")).hexdigest()


def paper_source(reading_2=None, **over) -> dict:
    s = {"work": "A generic printed work", "arxiv": "0000.00000v1", "pdf_sha256": "9" * 64, "statement": "Lemma 1",
         "page": 1, "reading_1": dict(READING_1), "reading_2": AGREES if reading_2 is None else reading_2}
    s.update(over)
    return s


def repository_source() -> dict:
    return {"repository": "generic-statements", "commit": "0" * 40, "file": "src/Statements.lean",
            "file_sha256": "7" * 64, "lines": "1-3", "reading_1": {"tool": "the file at that commit", "lines": "1-3"},
            "reading_2": dict(AGREES)}


def library_source() -> dict:
    return {"library": "Mathlib", "name": "FermatLastTheorem",
            "reading_1": {"tool": "the pinned library's source", "lines": "1-1"}, "reading_2": dict(AGREES)}


# ---------------------------------------------------------------- a small TOML writer for the fixture shapes
def _val(v) -> str:
    if isinstance(v, bool):
        return "true" if v else "false"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, str):
        return json.dumps(v)                       # a TOML basic string: ASCII, \uXXXX escapes
    if isinstance(v, (list, tuple)):
        return "[" + ", ".join(_val(x) for x in v) + "]"
    if isinstance(v, dict):
        return "{ " + ", ".join(f"{k} = {_val(x)}" for k, x in v.items()) + " }"
    raise TypeError(type(v))


def toml_text(doc: dict) -> str:
    lines, tables, arrays = [], {}, {}
    for k, v in doc.items():
        if k == "source":
            tables[k] = v
        elif k in ("envs", "signatures"):
            arrays[k] = v
        else:
            lines.append(f"{k} = {_val(v)}")
    for k, v in tables.items():
        lines += ["", f"[{k}]"] + [f"{a} = {_val(b)}" for a, b in v.items()]
    for k, items in arrays.items():
        for it in items:
            lines += ["", f"[[{k}]]"] + [f"{a} = {_val(b)}" for a, b in it.items()]
    return "\n".join(lines) + "\n"


def signature_block(**fields) -> str:
    """One more [[signatures]] table, as text appended at the end of a hypothesis.toml."""
    return "\n[[signatures]]\n" + "".join(f"{k} = {_val(v)}\n" for k, v in fields.items())


# ---------------------------------------------------------------- entries
@dataclass
class Entry:
    """A fixture entry as the Lean block, the checks and `sign` would leave it (complete and signed by default)."""
    name: str = LIT
    kind: str = "LITERATURE_THEOREM"
    lean_text: str = LIT_TEXT
    source: dict | None = None
    m2: list | None = None
    pairs: tuple = ((ENV_A, FP_A),)
    signed: tuple = ((ENV_A, FP_A),)
    signer: str = SIGNER
    line: str = LINE
    guards: tuple = ()
    pending_guards: tuple = ()
    n_checks: int = 1
    missing_record: bool = False
    controls: tuple = ()
    quote_first: bool = True
    name_explicit: bool = True
    name_records: bool = True
    show_m2: bool = True
    omit_explicit: bool = False
    card_extra: str = ""
    toml_extra: dict = field(default_factory=dict)

    def write(self, root) -> "Written":
        d = Path(root) / self.name
        (d / "checks").mkdir(parents=True, exist_ok=False)
        files: dict[str, bytes] = {}
        prints, envs = [], []
        for env, fp in self.pairs:
            first = f"∀ (n : ℕ), n + 0 = n  -- the card print, env {env[:12]}"
            explicit = f"@Eq ℕ (@HAdd.hAdd ℕ ℕ ℕ (@instHAdd ℕ instAddNat) n 0) n  -- env {env[:12]}"
            reading = json.dumps({"found": [], "env": env[:12]})
            files[f"print_card_{env[:12]}.txt"] = first.encode()
            files[f"print_explicit_{env[:12]}.txt"] = explicit.encode()
            files[f"reading_{env[:12]}.json"] = reading.encode()
            pair = {"env_digest": env, "fingerprint": fp, "elaborated_sha256": sha(first)}
            if not self.omit_explicit:
                pair["explicit_sha256"] = sha(explicit)
            pair["reading_sha256"] = sha(reading)
            envs.append(pair)
            prints.append((env, first, sha(explicit)))
        checks = []
        for i in range(self.n_checks):
            rec = json.dumps({"check": "refutation", "state": "run", "result": "not refuted", "n": i}).encode()
            files[f"check_{i}.json"] = rec
            checks.append(sha(rec))
        if self.controls:
            rec = json.dumps({"check": "transcription", "state": "run", "controls": list(self.controls)}).encode()
            files["transcription.json"] = rec
            checks.append(sha(rec))
        if self.missing_record:
            checks.append(sha(b"a record that is not under checks/"))
        guards = []
        for g in self.guards:
            if g in self.pending_guards:
                guards.append({"name": g, "witness_sha256": "PENDING"})
            else:
                w = json.dumps({"guard": g, "witness": "a kernel-checked proof, recorded"}).encode()
                files[f"witness_{g}.json"] = w
                guards.append({"name": g, "witness_sha256": sha(w)})
        m2 = DEFAULT_M2.get(self.lean_text, []) if self.m2 is None else list(self.m2)
        card = [f"# {self.name} ({self.kind})", "", "A generic fixture card.", "", "```lean", self.lean_text, "```", ""]
        for env, first, explicit_sha in prints:
            if self.quote_first:
                card += [f"The first print, env {env[:12]}:", "", "```", first, "```", ""]
            if self.name_explicit:
                card += [f"The explicit print: sha256 {explicit_sha}", ""]
        if self.show_m2 and m2:
            card += ["M-2:"] + [f"| `{op}` | guarded in the text |" for op in m2] + [""]
        if self.name_records and checks:
            card += ["The check records:"] + [f"- {s}" for s in checks] + [""]
        for g in guards:
            card += [f"Guard {g['name']}: witness {g['witness_sha256']}"]
        for c in self.controls:
            if c.get("result") == "did not separate":
                if c.get("range"):
                    card += [f"The control {c['name']} did not separate over {c['range']}."]
                if c.get("sentence"):
                    card += [c["sentence"]]
        if self.card_extra:
            card += ["", self.card_extra]
        card_text = "\n".join(card) + "\n"
        for name, data in files.items():
            (d / "checks" / name).write_bytes(data)
        (d / "card.md").write_text(card_text, encoding="utf-8")
        card_sha, text_sha = sha(card_text), sha(self.lean_text)
        doc = {"name": self.name, "kind": self.kind, "lean_text": self.lean_text, "lean_text_sha256": text_sha,
               "card_sha256": card_sha, "m2": m2, "guards": guards, "checks": checks,
               "source": self.source if self.source is not None else paper_source()}
        doc.update(self.toml_extra)
        doc["envs"] = envs
        doc["signatures"] = [{"signer": self.signer, "line": self.line, "date": DATE, "card_sha256": card_sha,
                              "lean_text_sha256": text_sha, "env_digest": env, "fingerprint": fp}
                             for env, fp in self.signed]
        (d / "hypothesis.toml").write_text(toml_text(doc), encoding="utf-8")
        return Written(d, card_sha, text_sha, card_text)


@dataclass
class Written:
    dir: Path
    card_sha256: str
    text_sha256: str
    card_text: str

    @property
    def toml(self) -> Path:
        return self.dir / "hypothesis.toml"


def draft(card_dir, name=LIT2, kind="LITERATURE_THEOREM", lean_text=LIT2_TEXT, source=None, **extra) -> Path:
    """A card directory for `hypothesis add`: the text, the source and the card draft, no hash, pair or signature."""
    d = Path(card_dir)
    d.mkdir(parents=True, exist_ok=False)
    doc = {"name": name, "kind": kind, "lean_text": lean_text, "m2": DEFAULT_M2.get(lean_text, []), "guards": [],
           "checks": [], "source": source if source is not None else paper_source(reading_2="PENDING")}
    doc.update(extra)
    (d / "hypothesis.toml").write_text(toml_text(doc), encoding="utf-8")
    (d / "card.md").write_text(f"# {name} ({kind}), a draft\n\n```lean\n{lean_text}\n```\n\nThe second reading: "
                               f"PENDING.\n", encoding="utf-8")
    return d


# ---------------------------------------------------------------- the digest, apart from the code
def digest_of(root) -> str:
    root = Path(str(root))
    files = sorted(p for p in root.rglob("*") if p.is_file()) if root.is_dir() else []
    doc = sorted(({"path": p.relative_to(root).as_posix(), "sha256": sha(p.read_bytes())} for p in files),
                 key=lambda e: e["path"])
    return sha(json.dumps(doc, sort_keys=True, separators=(",", ":"), ensure_ascii=False))


def field_digest(root) -> str:
    """v0.2 1.4's digest, over a list of fields (superseded by Q-1): only to show what it did not cover."""
    entries = []
    for d in sorted(Path(str(root)).iterdir()):
        t = d / "hypothesis.toml"
        if not t.is_file():
            continue
        doc = tomllib.loads(t.read_text(encoding="utf-8"))
        e = {k: doc.get(k) for k in ("name", "kind", "lean_text_sha256", "card_sha256")}
        e["envs"], e["signatures"] = doc.get("envs", []), doc.get("signatures", [])
        entries.append(e)
    entries.sort(key=lambda e: e["name"])
    return sha(json.dumps(entries, sort_keys=True, separators=(",", ":"), ensure_ascii=False))


def two_entry_registry(root) -> Path:
    """A literature entry and a conjecture, each complete and signed for ENV_A."""
    root = Path(root)
    Entry().write(root)
    Entry(name=CONJ, kind="CONJECTURE", lean_text=CONJ_TEXT, source=repository_source()).write(root)
    return root


def pin_to(monkeypatch, root, digest=None, *, soft=False) -> bool:
    """Move the loader's one place (registry._root) to `root` and the pin to its digest (by digest_of). With `soft`,
    a missing module is not an error here: the row then fails, or passes, on what it asserts itself."""
    try:
        from telperion.trust import registry, registry_pin
    except ImportError:
        if soft:
            return False
        raise
    monkeypatch.setattr(registry, "_root", lambda: Path(root))
    monkeypatch.setattr(registry_pin, "REGISTRY_PIN", digest_of(root) if digest is None else digest)
    return True


def checkout(tmp_path) -> Path:
    """A git checkout with an empty src/telperion/hypotheses/ (where `add` and `sign` write, s-3)."""
    root = Path(tmp_path) / "checkout"
    (root / HYP).mkdir(parents=True)
    subprocess.run(["git", "init", "-q", str(root)], check=True, capture_output=True)
    return root


def snapshot(root) -> dict:
    """Every file under `root` (its .git aside) by its sha256: a refusal writes nothing."""
    root = Path(root)
    return {str(p.relative_to(root)): sha(p.read_bytes()) for p in sorted(root.rglob("*"))
            if p.is_file() and ".git" not in p.relative_to(root).parts}


@contextlib.contextmanager
def recording_opens():
    """Every path opened through open, io.open or Path.open while inside (row 15). Restored on exit."""
    import builtins
    seen: list[Path] = []
    real_open, real_path_open = builtins.open, pathlib.Path.open

    def rec(file, *a, **k):
        if isinstance(file, (str, bytes, os.PathLike)):
            seen.append(Path(os.fsdecode(file)).resolve())
        return real_open(file, *a, **k)

    def rec_path(self, *a, **k):
        seen.append(Path(self).resolve())
        return real_path_open(self, *a, **k)

    builtins.open = io.open = rec
    pathlib.Path.open = rec_path
    try:
        yield seen
    finally:
        builtins.open = io.open = real_open
        pathlib.Path.open = real_path_open


def opened_outside(seen, root) -> list[Path]:
    r = Path(root).resolve()
    return [p for p in seen if not p.is_relative_to(r)]
