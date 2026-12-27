"""The emitter-kernel-2 job's own helpers (EK2 item; bb's h-1: one home for them, so tests/c7_census.py is imported and
never edited for an EK2 row, and an edit here starts only the EK2 job). No Lean is run by importing this module.

- base_problems / write_base / BASE_HEAD: the job's base row, the census's SOS pair built again in this job (Q-E2):
  the same texts as the census (held by md5 against the L1 record in the test file), judged by the census's rules.
- ek2_out(): the folder the job's tables and raw outputs go to: $EK2_OUT, else a temp dir, never the checkout. The
  one read of EK2_OUT; nothing here reads the census's own folder or the run labels.
- pinned_builder(): one Lean build per call in the pinned env, the census's call (bb t-1, for the rows that follow).
"""
from __future__ import annotations

import os
import tempfile
import time
from pathlib import Path

import c7_census as C

BASE_HEAD = "row\temitter\tkind\ttext_md5\toutcome\tclaim\twall_s"


def base_problems(true_outcome: str, forged_outcome: str, at_claim) -> list[str]:
    """The pair rule on the base row: the true twin BUILT; the forged twin NOT BUILT, at its claim. [] passes."""
    out = []
    if true_outcome != "BUILT":
        out.append(f"the true twin {true_outcome}")
    if forged_outcome == "BUILT":
        out.append("VOID: the forged twin BUILT")
    elif not at_claim:
        out.append("VOID: the forged twin fails NOT at its claim")
    return out


def write_base(out: Path, rows: list[dict]) -> Path:
    """out/base_readings.tsv: BASE_HEAD, then one line per row (its BASE_HEAD fields), in order."""
    p = Path(out) / "base_readings.tsv"
    cols = BASE_HEAD.split("\t")
    p.write_text("\n".join([BASE_HEAD, *("\t".join(str(r[c]) for c in cols) for r in rows)]) + "\n", encoding="utf-8")
    return p


def ek2_out() -> Path:
    """$EK2_OUT when set, else a fresh temp dir (never inside the checkout)."""
    v = os.environ.get("EK2_OUT")
    out = Path(v) if v else Path(tempfile.mkdtemp(prefix="ek2-out-"))
    out.mkdir(parents=True, exist_ok=True)
    return out


def pinned_builder(lean_env: str, out: Path, *, cap_s: int = 900):
    """build(text, module, against=None) -> (outcome, first_error, raw, wall_s), one Lean process per call in the
    pinned env: the census's build_module call (its wrapper, its cap). Each module gets a fresh work dir, kept in
    build.wds; `against` adds that earlier module's build folder to the search path. Each raw output goes to
    out/raw/<module>.out as "exit <rc>" then the output. BUILT iff the build succeeded with no first error."""
    from telperion.checks import lean_replay
    from telperion.checks.build import build_module
    pinned = lean_replay.pinned_env(lean_env)
    (Path(out) / "raw").mkdir(parents=True, exist_ok=True)
    wds: dict = {}

    def build(text: str, module: str, against: str | None = None):
        wd = Path(tempfile.mkdtemp(prefix=f"ek2_{module}_"))
        wds[module] = wd
        search = list(pinned.entries) + ([str(wds[against] / "build")] if against else [])
        t0 = time.time()
        res = build_module(text, module, workdir=wd, search=search, prefix=lean_replay.default_wrapper(),
                           lean=pinned.lean, timeout=cap_s)
        wall = round(time.time() - t0, 2)
        raw = res.output or ""
        (Path(out) / "raw" / f"{module}.out").write_text(f"exit {res.rc}\n{raw}", encoding="utf-8")
        fe = C.first_error(raw)
        return ("BUILT" if res.ok and not fe else "NOT BUILT"), fe, raw, wall

    build.wds = wds
    build.out = Path(out)
    return build


# ---------------------------------------------------------------- C-14 S-1 (C14_S1_NOTE v0.3; bb h-1, t-2, u-1)
#: The four fixtures (note section 4), ASCII only. Each declares one theorem at top level; all four conclude
#: `(1 : Nat) = 2` from a hypothesis that is contradictory or empty, and differ only in where its meaning comes from.
C14S1_TWIN = ("import Mathlib\n"
              "theorem c14_twin : (5 : Nat) < 3 -> (1 : Nat) = 2 := by\n"
              "  intro h\n"
              "  omega\n")
C14S1_INST = ("import Mathlib\n"
              "structure S1Tok where\n"
              "  v : Nat\n"
              "instance : LT S1Tok := { lt := fun a b => a.v < b.v }\n"
              "theorem c14_inst : S1Tok.mk 5 < S1Tok.mk 3 -> (1 : Nat) = 2 := by\n"
              "  intro h\n"
              "  have h' : (5 : Nat) < 3 := h\n"
              "  omega\n")
C14S1_DEF = ("import Mathlib\n"
             "def s1Small (n : Nat) : Prop := n < 3\n"
             "theorem c14_def : s1Small 5 -> (1 : Nat) = 2 := by\n"
             "  intro h\n"
             "  have h' : (5 : Nat) < 3 := h\n"
             "  omega\n")
C14S1_SRCH = ("import Mathlib\n"
              "structure S1Void where\n"
              "  no : False\n"
              "instance : IsEmpty S1Void := { false := fun x => x.no }\n"
              "theorem c14_srch : S1Void -> (1 : Nat) = 2 := by\n"
              "  intro x\n"
              "  exact x.no.elim\n")
C14_TEXTS = {"TWIN": C14S1_TWIN, "INST": C14S1_INST, "DEF": C14S1_DEF, "SRCH": C14S1_SRCH}
C14_THEOREMS = {"TWIN": "c14_twin", "INST": "c14_inst", "DEF": "c14_def", "SRCH": "c14_srch"}
#: The C-14 rows' own table (F-3: kept apart from l2_readings.tsv) and its head.
C14_TSV = "s1_readings.tsv"
C14_TSV_HEAD = "row\tmodule\ttext_md5\texit\twall_s\tV3FULL\topen_columns\texamined_full\tnote"
#: u-1: four calls at the per-call cap (720 s, the bound's 12:00), so the budget never cuts a row before its own cap.
C14_BUDGET_S = 4 * C.L2_PER_CALL_S


def c14_judge(row: str, reading: dict) -> str:
    """The row's verdict from its reading (V3FULL, examined_full, note): TWIN, the control, is PASS only on VACUOUS
    1/1, else VOID; INST is PASS unless it reads VACUOUS or was not read, which is STOP (fails closed); DEF and SRCH
    are RECORDED whatever they read."""
    if row == "TWIN":
        return "PASS" if (reading.get("V3FULL"), reading.get("examined_full")) == ("VACUOUS", "1/1") else "VOID"
    if row == "INST":
        v = reading.get("V3FULL")
        return "STOP" if v in ("VACUOUS", "-", None) or reading.get("note") != "-" else "PASS"
    if row in ("DEF", "SRCH"):
        return "RECORDED"
    raise ValueError(f"not a C-14 row: {row!r}")


def c14_obj(theorem: str, **entry) -> str:
    """A check-built --json stdout with one theorem entry (N10's `_obj`, copied here with the theorem a parameter)."""
    import json
    base = {"V3FULL": "PROBE_ONLY", "open_columns": ["V4=PROBE_ONLY"], "examined_full": "1/1"}
    base.update(entry)
    return json.dumps({"schema": "telperion.check/2", "theorems": {theorem: base}})


# ---------------------------------------------------------------- L3 staging 1 (L3_INC1_SHEET v0.2; L3S1_RED_EXPECTED
# v0.1 + addenda 1 and 2): one sample of emit_sos's and emit_rational_sos's output through the tie path, on the
# statement R2 renders for its polynomial over nonnegative variables (the orthant, F-1). Only the L3 rows use these.
L3_CLASSES = ("SOSEmitter", "RationalSOSEmitter", "ConeFarkasEmitter", "ConstrainedSOSEmitter")
#: The family's symbol names, IN ORDER (F-2): the tie applies the certificate to x1..xn in intro order.
L3_SYMBOLS = {"SOSEmitter": ("x",), "RationalSOSEmitter": ("x", "y"), "ConeFarkasEmitter": ("x",),
              "ConstrainedSOSEmitter": ("x", "y")}
_L3_STEM = {"SOSEmitter": "Sos", "RationalSOSEmitter": "RationalSos", "ConeFarkasEmitter": "Cone",
            "ConstrainedSOSEmitter": "ConstrainedSos"}
_L3_MODULE = {"SOSEmitter": "telperion.emit_sos", "RationalSOSEmitter": "telperion.emit_rational_sos",
               "ConeFarkasEmitter": "telperion.emit_cone", "ConstrainedSOSEmitter": "telperion.emit_constrained_sos"}


def _x():
    import sympy as sp
    return sp.Symbol("x")


def _xy():
    import sympy as sp
    return sp.Symbol("x"), sp.Symbol("y")


def _motzkin(x, y):
    return x ** 4 * y ** 2 + x ** 2 * y ** 4 - 3 * x ** 2 * y ** 2 + 1


#: Q-3 and z-2: each class's polynomial, over plain symbols. The NL3_F2 row holds it equal to the adapter's own.
L3_TARGET = {
    "SOSEmitter": lambda: _x() ** 2 + 1,
    "RationalSOSEmitter": lambda: _motzkin(*_xy()),
    "ConeFarkasEmitter": lambda: _x() ** 2,                              # L3 batch 2: adapter_cone_farkas's x^2
    "ConstrainedSOSEmitter": lambda: _xy()[0] ** 2 * _xy()[1] + _xy()[1],  # adapter_constrained_s_o_s's _P
}
#: v-1: the only statuses that count as the tie path refusing a forged certificate. A crash is not a refusal.
L3_REFUSALS = ("KERNEL_REJECTED", "NOT_TIED")
L3_HEAD = ("row\temitter\tmodule\tkind\ttwin_md5\tcert_md5\tstmt_md5\tcert_body_md5\ttwin_body_md5\tstatus\t"
           "verdict_row\tverdict_emitter\tattributed\taxioms\twall_s\tnote")
L3_TSV = "l3_readings.tsv"
_L3_TWINS: dict = {}


def _md5(text: str) -> str:
    import hashlib
    return hashlib.md5(text.encode("utf-8")).hexdigest()


def _adapter(cls: str):
    import telperion.negctrl_adapters  # noqa: F401 - registers every adapter
    from telperion.negative_control_harness import registered_adapters
    ads = [a for a in registered_adapters().values() if a.emitter_name == cls]
    assert len(ads) == 1, (cls, len(ads))
    return ads[0]


def _census_row(cls: str) -> dict:
    if not _L3_TWINS:
        _L3_TWINS.update({r["emitter"]: r for r in C.census_texts() if r["emitter"] in L3_CLASSES})
    return _L3_TWINS[cls]


def l3_twin_text(cls: str, kind: str) -> str:
    """The census twin of that kind (true or forged), exactly as the census builds it."""
    return _census_row(cls)[kind]


def l3_name(cls: str, kind: str = "true") -> str:
    return "L3" + _L3_STEM[cls] + ("Forged" if kind == "forged" else "")


def l3_symbols(cls: str) -> tuple:
    import sympy as sp
    return tuple(sp.Symbol(n, nonnegative=True) for n in L3_SYMBOLS[cls])


def _nonneg(expr, cls: str):
    import sympy as sp
    return expr.xreplace({sp.Symbol(n): s for n, s in zip(L3_SYMBOLS[cls], l3_symbols(cls))})


def _body(cls: str, kind: str) -> str:
    ad = _adapter(cls)
    make = ad.make_true_cert if kind == "true" else ad.make_false_cert
    return ad.emit_call(make(), C.NAMES[kind])


def l3_cert(cls: str, kind: str, namespace: str | None = None) -> str:
    """F-4: the census twin's body (the adapter's own emit_call, as the census makes it), under the kernel path's
    TelperionK.<name> namespace by LeanProfile.file_shell, the one writer of namespace lines."""
    from telperion.lean import LeanProfile
    ns = namespace or f"TelperionK.{l3_name(cls, kind)}"
    return LeanProfile(namespace=(ns,)).file_shell(f"/- L3 sample (EK2): {cls} {kind} -/", _body(cls, kind))


def _strip_blank(lines: list) -> list:
    while lines and not lines[0].strip():
        lines = lines[1:]
    while lines and not lines[-1].strip():
        lines = lines[:-1]
    return lines


def cert_body_md5(cert_text: str) -> str:
    """z-1: the md5 of the Cert's lines strictly between `namespace ...` and its `end ...`, blank ends stripped."""
    lines = cert_text.splitlines()
    i = next(k for k, ln in enumerate(lines) if ln.startswith("namespace "))
    j = max(k for k, ln in enumerate(lines) if ln.startswith("end "))
    return _md5("\n".join(_strip_blank(lines[i + 1:j])))


def twin_body_md5(twin_text: str) -> str:
    """z-1: the md5 of the census twin after its first (import) line, blank ends stripped the same way."""
    return _md5("\n".join(_strip_blank(twin_text.splitlines()[1:])))


def _unit(name: str, cls: str, kind: str, expr):
    from telperion.kernel.pipeline import ProveUnit, RungEvent
    syms = l3_symbols(cls)

    def rungs(namespace):
        yield RungEvent(emitter=cls, lean=l3_cert(cls, kind, tuple(namespace)[0]), theorem=C.NAMES[kind])
    return ProveUnit(name=name, expression=str(expr), expr=expr, symbols=syms, namespace=None, rungs=rungs)


def l3_unit(cls: str, kind: str):
    """The ProveUnit for one L3 row: R2 renders the class's polynomial over its symbols re-declared nonnegative (F-2);
    the rung source yields ONE event, the twin's body under the namespace the pipeline gives."""
    return _unit(l3_name(cls, kind), cls, kind, _nonneg(L3_TARGET[cls](), cls))


def l3_plant_unit():
    """(d): the SOS TRUE twin's Cert, unchanged, against x^2 + 2: true on the orthant, implied, but not equal."""
    return _unit("L3SosPlant", "SOSEmitter", "true", _nonneg(_x() ** 2 + 2, "SOSEmitter"))


def l3_plant2_unit():
    """L3 batch 2 (bb f-4): the ConstrainedSOS TRUE twin's Cert, unchanged, against x^2*y + 2*y: true on the orthant
    and implied with h2, but not equal by ring, so the tie build must fail (row 6)."""
    x, y = _xy()
    return _unit("L3ConstrainedSosPlant", "ConstrainedSOSEmitter", "true", _nonneg(x ** 2 * y + 2 * y,
                                                                                     "ConstrainedSOSEmitter"))


def l3_forged_refused(row: dict) -> bool:
    """v-1: True iff the forged row's status is a named refusal of the tie path."""
    return row.get("status") in L3_REFUSALS


def l3_row(meta: dict, verdict, wall_s: float) -> dict:
    """One l3_readings row from its fixed fields (`meta`) and the pipeline's final verdict (None: NO_VERDICT)."""
    row = dict.fromkeys(L3_HEAD.split("\t"), "-")
    row.update(meta)
    if verdict is None:
        row["status"] = "NO_VERDICT"
    else:
        st = verdict.status
        row.update(status=getattr(st, "value", str(st)), verdict_row=str(verdict.row),
                   verdict_emitter=str(verdict.emitter), attributed=str(verdict.attributed),
                   axioms=",".join(sorted(verdict.axioms or ())))
    row["wall_s"] = str(round(wall_s, 2))
    return row


def _masked(text: str) -> str:
    """Home to ~ and the temp root (and its realpath) to <tmp>, in a text written to the out folder (D-1)."""
    import os
    for root in sorted({tempfile.gettempdir(), os.path.realpath(tempfile.gettempdir())}, key=len, reverse=True):
        text = text.replace(root, "<tmp>")
    return text.replace(os.path.expanduser("~"), "~")


def write_verdict(out: Path, rid: str, outcome, exc: Exception | None = None) -> Path:
    """D-1 (bb 0baefcc2): out/raw/L3_<row>.verdict.json, the row's whole verdict and the outcome's facts, masked."""
    import json
    v = getattr(outcome, "final", None)
    data = {k: getattr(v, k, None) for k in ("status", "row", "stage", "detail", "emitter", "attributed", "axioms",
                                          "vacuity_label")}
    if v is not None:
        data["status"] = getattr(v.status, "value", str(v.status))
    for k in ("statement_text", "vacuity", "cache", "refusals", "ledger_errors"):
        data[k] = getattr(outcome, k, None)
    data["exception"] = None if exc is None else f"{type(exc).__name__}: {exc}"
    p = Path(out) / "raw" / f"L3_{rid}.verdict.json"
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(_masked(json.dumps(data, sort_keys=True, indent=1, default=str)) + "\n", encoding="utf-8")
    return p


def write_l3(out: Path, rows: list[dict]) -> Path:
    """out/l3_readings.tsv: L3_HEAD, then one line per row, in order. No run or commit line (o9 C52)."""
    p = Path(out) / L3_TSV
    cols = L3_HEAD.split("\t")
    p.write_text("\n".join([L3_HEAD, *("\t".join(str(r[c]) for c in cols) for r in rows)]) + "\n", encoding="utf-8")
    return p


def l3_run(prove, out: Path) -> list[dict]:
    """The L3 rows in order: the plant first (d-3, the same session), then the true rows, then the forged rows.
    Each is `prove(unit)` (the E-1 harness in the lean fixture); a raise is recorded as NO_VERDICT with its type in
    the note, never as a refusal (v-1). Writes l3_readings.tsv under `out` and returns the rows."""
    from telperion.kernel.render_ref import render_stmt
    plan = [("L3.PLANT", "SOSEmitter", "plant", l3_plant_unit()),
            ("L3.PLANT2", "ConstrainedSOSEmitter", "plant", l3_plant2_unit())]
    plan += [(f"L3.{_census_row(c)['nn']}", c, "true", l3_unit(c, "true")) for c in L3_CLASSES]
    plan += [(f"L3T.{_census_row(c)['nn']}", c, "forged", l3_unit(c, "forged")) for c in L3_CLASSES]
    rows = []
    for rid, cls, kind, unit in plan:
        tkind = "true" if kind == "plant" else kind
        cert = next(iter(unit.rungs((f"TelperionK.{unit.name}",)))).lean
        twin = l3_twin_text(cls, tkind)
        meta = {"row": rid, "emitter": cls, "module": _L3_MODULE[cls], "kind": kind, "twin_md5": _md5(twin),
                "cert_md5": _md5(cert), "stmt_md5": _md5(render_stmt(unit.expr, unit.symbols).prop),
                "cert_body_md5": cert_body_md5(cert), "twin_body_md5": twin_body_md5(twin)}
        note, outcome, err = "-", None, None
        t0 = time.time()
        try:
            outcome = prove(unit)
            verdict = outcome.final
        except Exception as exc:                        # noqa: BLE001 - recorded, never read as a refusal (v-1)
            verdict, note, err = None, f"prove raised {type(exc).__name__}", exc
        wall = time.time() - t0
        write_verdict(out, rid, outcome, err)
        if verdict is not None:
            parts = [p for p in ((str(verdict.stage) if verdict.stage else ""),
                                 (str(verdict.detail)[:200] if verdict.detail else "")) if p]   # q-4 (L3S1 n-1)
            note = _masked(" ".join(": ".join(parts).replace("\t", " ").split("\n"))) or "-"
        row = l3_row(meta, verdict, wall)
        row["note"] = note
        rows.append(row)
    write_l3(out, rows)
    return rows
