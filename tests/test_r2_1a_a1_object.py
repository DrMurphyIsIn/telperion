"""R2-1a a-1 (arch R2_1A_A1_NOTE v0.2 2f0f870c and v0.3; bb's reviews a9bd5bf2, 918ab631): the prove/4 object, its
strict reader, the count and the record makers, the tactic's version 3, and the doors' refusal of a caller-supplied
provenance. RED rows, written before any code; fakes only, no Lean (no kernel path runs: the pipeline is faked).

Objects for the reader are built by hand: today's prove/3 object of a fake outcome (test_k2_cli.outcome) with the /4
keys put in, so the reader's rows do not depend on the writer. Each row imports a new name inside its own test."""
from __future__ import annotations

import copy
import hashlib
import inspect
import json
import re

import pytest

from a2_registry_fixtures import LIT, Entry, digest_of, pin_to
from telperion import cli, mcp_kernel
from telperion.trust.claims import Status
from test_k2_cli import BLOCK, CHECKED, REASM, outcome, rv

NAME = "GRH-PRIM.v1"
REG = "1" * 64
D = "d" * 64


def _P():
    from telperion.trust import provenance
    return provenance


def _J():
    from telperion.kernel import prove_json
    return prove_json


def _rend(digest=D, sha="a" * 64):
    return {"kind": "rendered", "renderer": "R2", "renderer_digest": digest, "input_sha256": sha,
            "typed_operations": 0, "rendered_operations": 0}          # v0.5 m-1: the two counts, no derived key


def _p4(status="KERNEL_CHECKED", *, prov=None, names=(), fp="f" * 64, env="e" * 64, vacuity="FULL") -> dict:
    """A well-formed prove/4 object by hand, from today's KERNEL_CHECKED prove/3 object of a fake outcome."""
    k = cli._kernel_json(outcome(CHECKED), None)
    k = copy.deepcopy(k)
    k["schema"] = "telperion.prove/4"
    k["verdict"], k["proved"] = status, status == "KERNEL_CHECKED"
    k["kernel"]["statement_fingerprint"], k["kernel"]["env_digest"] = fp, env
    k["kernel"]["vacuity"] = {"label_version": "v3", "outcome": vacuity, "label": "x", "columns": {}, "examined": "1/1",
                              "witness": None, "counterexample": None}
    k["kernel"]["provenance"] = prov if prov is not None else _rend()
    k["kernel"]["hypotheses"] = {"registry_digest": REG if names else None,
                                 "names": [{"name": n, "fingerprint": "2" * 64} for n in names]}
    k["kernel"]["conditional"] = None
    if status != "KERNEL_CHECKED":
        k["aux_lemma"] = None
        k["kernel"]["failure"] = {"cls": status, "stage": status.lower(), "detail": "", "telperion_bug": False,
                                  "row": "x"}
    if status == "CONDITIONAL":
        k["kernel"]["conditional"] = {r: {"state": "not_run"} for r in
                                      ("refutation_attempts", "decidable_instances", "unused_hypothesis_check")}
        k["kernel_checked"] = True
    if status == "STATEMENT_UNSIGNED":
        k["kernel"]["provenance"] = {"kind": "unsigned", "why": "proposer-written"}
        k["kernel"]["statement_text"] = k["kernel"]["statement_fingerprint"] = None
        k["kernel"]["hypotheses"] = {"registry_digest": None, "names": []}
        k["kernel_checked"] = k["certificate_emitted"] = False
        k["lean_block"] = None
    return k


def _card():
    return {"kind": "card", "card_sha256": "c" * 64, "text_sha256": "b" * 64, "fingerprint": "f" * 64,
            "env_digest": "e" * 64, "signer": "role:user"}          # a-2 (bb's Q-4): D-c's one signer word


# ---------------------------------------------------------------- R-9, R-14: the input hash (p-4, p-11)
def _canon(expression, symbols, name, hypotheses=()):
    doc = {"expression": expression, "hypotheses": list(hypotheses), "name": name, "symbols": list(symbols)}
    return hashlib.sha256(json.dumps(doc, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
                          .encode("utf-8")).hexdigest()


def test_R14_the_input_hash_is_the_canonical_json_and_injective():
    P = _P()
    a, b = P.input_sha256("1", ["ab", "c"], "g"), P.input_sha256("1", ["a", "bc"], "g")
    assert a != b and a == _canon("1", ["ab", "c"], "g")


def test_R14_control_a_plain_join_would_merge_the_two_inputs():
    assert "".join(["ab", "c"]) == "".join(["a", "bc"]) and _canon("1", ["ab", "c"], "g") != _canon("1", ["a", "bc"], "g")


def test_R9_the_hypothesis_names_are_inside_the_input_hash():
    P = _P()
    assert P.input_sha256("u", ["u"], "g", (NAME,)) != P.input_sha256("u", ["u"], "g") \
        == P.input_sha256("u", ["u"], "g", ())


# ---------------------------------------------------------------- R-10: the registry's names and env (p-5, Q-6)
# a-2 (row 8, moved with a-2's GREEN): a-1's dict registry is gone; the rows run through a-2's loader over a fixture
# registry, pinned, so no test keeps a second registry shape. LIT is a generic fixture entry with a pair for env "e".
def _loaded_pairs(tmp_path, monkeypatch) -> dict:
    from telperion.trust import registry
    root = tmp_path / "reg"
    Entry(pairs=(("e" * 64, "2" * 64),), signed=(("e" * 64, "2" * 64),)).write(root)
    pin_to(monkeypatch, root)
    return registry.load_registry().pairs()


@pytest.mark.parametrize("names,env,needle", [(("NOPE.v1",), "e" * 64, "NOPE.v1"), ((LIT,), "0" * 64, LIT)],
                         ids=["unknown-name", "other-env"])
def test_R10_an_unknown_name_or_another_envs_entry_is_refused(tmp_path, monkeypatch, names, env, needle):
    why = _P().check_hypotheses(names, _loaded_pairs(tmp_path, monkeypatch), env)
    assert isinstance(why, str) and needle in why, why


def test_R10_control_the_registrys_name_in_its_env(tmp_path, monkeypatch):
    assert _P().check_hypotheses((LIT,), _loaded_pairs(tmp_path, monkeypatch), "e" * 64) is None


# ---------------------------------------------------------------- R-16 (Q-5, A-5): older objects
def _v1():
    return {"proved": True, "verdict": "PROVED", "aux_lemma": "x", "emitter": "DirectPolyaEmitter",
            "over_all_reals": False, "counterexample": None, "hints": [], "detail": "", "certificate_emitted": True,
            "kernel_checked": False, "kernel_stage": "not_run", "label": "CERTIFICATE_EMITTED", "refusals": [],
            "gate_errors": []}


@pytest.mark.parametrize("which", ["prove/3", "v1", "version-2", "prove/2"])
def test_R16_an_older_object_is_refused_where_a_record_or_count_is_made(which):
    J = _J()
    obj = {"prove/3": lambda: cli._kernel_json(outcome(CHECKED), None),
           "v1": _v1, "version-2": lambda: {**_v1(), "version": 2, "lean_block": None, "theorem": None,
                                             "kernel": {}},
           "prove/2": lambda: {**cli._kernel_json(outcome(CHECKED), None), "schema": "telperion.prove/2"}}[which]()
    if which == "prove/3":
        obj["schema"] = "telperion.prove/3"
    with pytest.raises(J.ProveJsonRefused):
        J.read_prove_json(obj)
    with pytest.raises(_P().RecordRefused):                # trust is L0: the count raises trust's own refusal
        _P().count([obj])


def test_R16_a_prove3_object_reads_for_display_as_not_recorded_and_no_record_takes_it():
    obj = cli._kernel_json(outcome(CHECKED), None)
    obj["schema"] = "telperion.prove/3"
    copy_ = _J().read_prove_json(obj, display=True)
    assert copy_["kernel"]["provenance"]["kind"] == "not_recorded" and copy_["schema_read"] == "telperion.prove/3"
    assert not _P().unconditional_record_ok(copy_) and not _P().conditional_record_ok(copy_)


@pytest.mark.parametrize("change", ["unknown-key", "missing-key"])
def test_R16_the_reader_refuses_an_unknown_or_a_missing_key(change):
    obj = _p4()
    if change == "unknown-key":
        obj["extra"] = 1
    else:
        del obj["kernel"]["provenance"]
    with pytest.raises(_J().ProveJsonRefused):
        _J().read_prove_json(obj)


def test_R16_control_a_well_formed_prove4_object_reads():
    assert _J().read_prove_json(_p4())["verdict"] == "KERNEL_CHECKED"


# ---------------------------------------------------------------- R-17 (p-9), R-32 (U-4), R-36 (s-2): cross-field
def _break(rule):
    o = {"proved-without-kc": lambda: {**_p4("VACUOUS"), "proved": True},
         "kc-with-names": lambda: _p4(names=(NAME,)),
         "kc-unsigned": lambda: _p4(prov={"kind": "unsigned", "why": "x"}),
         "kc-with-conditional": lambda: {**_p4(), "kernel": {**_p4()["kernel"], "conditional": {}}},
         "conditional-without-names": lambda: _p4("CONDITIONAL", prov=_card()),
         "unsigned-other-status": lambda: _p4("VACUOUS", prov={"kind": "unsigned", "why": "x"}),
         "statement-unsigned-bound-kind": lambda: {**_p4("STATEMENT_UNSIGNED"),
                                                   "kernel": {**_p4("STATEMENT_UNSIGNED")["kernel"],
                                                              "provenance": _rend()}},
         "statement-unsigned-with-text": lambda: {**_p4("STATEMENT_UNSIGNED"),
                                                  "kernel": {**_p4("STATEMENT_UNSIGNED")["kernel"],
                                                             "statement_text": "x"}},
         "conditional-record-run": lambda: _with_records(_p4("CONDITIONAL", prov=_card(), names=(NAME,))),
         "not-recorded-given": lambda: _p4(prov={"kind": "not_recorded"}),
         "unknown-renderer": lambda: _p4(prov={**_rend(), "renderer": "R9"}),
         }[rule]
    return o()


def _with_records(o):
    o["kernel"]["conditional"]["refutation_attempts"] = {"state": "run"}
    return o


RULES = ["proved-without-kc", "kc-with-names", "kc-unsigned", "kc-with-conditional", "conditional-without-names",
         "unsigned-other-status", "statement-unsigned-bound-kind", "statement-unsigned-with-text",
         "conditional-record-run", "not-recorded-given", "unknown-renderer"]


@pytest.mark.parametrize("rule", RULES)
def test_R17_an_object_that_breaks_one_cross_field_rule_is_refused(rule):
    with pytest.raises(_J().ProveJsonRefused):
        _J().read_prove_json(_break(rule))


@pytest.mark.parametrize("status,kw", [("KERNEL_CHECKED", {}), ("CONDITIONAL", {"prov": _card(), "names": (NAME,)}),
                                       ("STATEMENT_UNSIGNED", {}), ("VACUOUS", {})],
                         ids=["kc", "conditional", "unsigned", "vacuous"])
def test_R17_control_each_well_formed_object_reads(status, kw):
    assert _J().read_prove_json(_p4(status, **kw))["verdict"] == status


@pytest.mark.parametrize("value", ["conditional", 1, 0, None], ids=["str", "one", "zero", "null"])
def test_R32_proved_is_a_strict_bool(value):
    o = _p4()
    o["proved"] = value
    with pytest.raises(_J().ProveJsonRefused):
        _J().read_prove_json(o)


@pytest.mark.parametrize("hyp", [{"registry_digest": REG, "names": []},
                                 {"registry_digest": None, "names": [{"name": NAME, "fingerprint": "2" * 64}]}],
                         ids=["digest", "names"])
def test_R36_statement_unsigned_hypotheses_are_exactly_null_and_empty(hyp):
    o = _p4("STATEMENT_UNSIGNED")
    o["kernel"]["hypotheses"] = hyp
    with pytest.raises(_J().ProveJsonRefused):
        _J().read_prove_json(o)


# ---------------------------------------------------------------- R-18 (Q-4), R-19 (C-4): the count and the records
def test_R18_the_count_takes_full_kernel_checked_fingerprints_per_kind_env_and_digest():
    P = _P()
    objs = [_p4(fp="1" * 64), _p4(fp="1" * 64), _p4(fp="3" * 64, vacuity="OPEN"),
            _p4("CONDITIONAL", prov=_card(), names=(NAME,)), _p4("STATEMENT_UNSIGNED"), _p4("VACUOUS"),
            _p4(fp="4" * 64, prov={"kind": "benchmark", "benchmark": "bench", "file_sha256": "5" * 64, "item": "i1",
                                   "fingerprint": "4" * 64})]
    got = P.count(objs)
    assert got[("rendered", f"R2@{D}", "e" * 64)] == {"FULL": 1, "OPEN": 1}
    assert got[("benchmark", f"bench@{'5' * 64}", "e" * 64)] == {"FULL": 1, "OPEN": 0}
    assert len(got) == 2
    src = inspect.getsource(P.count)
    assert "kernel_checked" not in src and '"proved"' not in src and "'proved'" not in src


def test_R18_control_one_more_full_with_a_new_fingerprint_adds_one():
    P = _P()
    assert P.count([_p4(fp="1" * 64), _p4(fp="6" * 64)])[("rendered", f"R2@{D}", "e" * 64)]["FULL"] == 2


def test_R19_the_record_makers_keep_conditional_and_unconditional_apart(tmp_path, monkeypatch):
    # a-2 (moved with a-2's GREEN; the user's entries 25 and 26): the conditional record takes only names that resolve
    # at the pinned registry, so the object names LIT of a fixture registry, pinned, with that registry's digest
    P = _P()
    root = tmp_path / "reg"
    Entry(pairs=(("e" * 64, "2" * 64),), signed=(("e" * 64, "2" * 64),)).write(root)
    pin_to(monkeypatch, root)
    kc, cond = _p4(), _p4("CONDITIONAL", prov=_card(), names=(LIT,))
    cond["kernel"]["hypotheses"]["registry_digest"] = digest_of(root)
    assert P.unconditional_record_ok(kc) and not P.unconditional_record_ok(cond)
    assert P.conditional_record_ok(cond) and not P.conditional_record_ok(kc)


# ---------------------------------------------------------------- R-25 (P-6), R-30 (h-2): the MCP door and the digest
def _keys(o):
    return set(o)


def test_R25_the_mcp_door_refuses_a_worker_output_that_is_not_prove4():
    o = cli._kernel_json(outcome(CHECKED), None)
    o["schema"] = "telperion.prove/3"
    assert mcp_kernel.accept_output(json.dumps(o).encode(), _keys(o)) is None


def test_R30_the_reader_checks_the_digests_form_not_the_current_constant():
    from telperion.kernel import render_ref
    old = _p4(prov=_rend(digest="7" * 64))
    assert "7" * 64 != render_ref.RENDER_DIGEST and _J().read_prove_json(old)["verdict"] == "KERNEL_CHECKED"
    with pytest.raises(_J().ProveJsonRefused):
        _J().read_prove_json(_p4(prov=_rend(digest="XYZ")))


def test_R30_the_mcp_door_takes_only_the_current_digest_for_a_same_run_object():
    from telperion.kernel import render_ref
    cur, old = _p4(prov=_rend(digest=render_ref.RENDER_DIGEST)), _p4(prov=_rend(digest="7" * 64))
    assert mcp_kernel.accept_output(json.dumps(cur).encode(), _keys(cur)) is not None
    assert mcp_kernel.accept_output(json.dumps(old).encode(), _keys(old)) is None


# ---------------------------------------------------------------- R-33 (N-2), R-34 (N-3): tie and aux_lemma
ACCEPTED_NOT_KC = [("VACUOUS", "14v", "vacuous"), ("VACUITY_OPEN", "14o", "open")]


@pytest.mark.parametrize("status,row,stage", ACCEPTED_NOT_KC, ids=["vacuous", "vacuity-open"])
def test_R33_R34_tie_matches_and_aux_lemma_is_null_on_an_accepted_status_that_is_not_kc(status, row, stage):
    v = rv(Status[status], row, stage, "x", attributed=True, axioms=("propext",))
    k = cli._kernel_json(outcome(v, reassembly=(REASM, BLOCK), olean_sha256="d" * 64), None)
    assert (k["kernel"]["tie"], k["aux_lemma"], k["lean_block"]) == ("MATCH", None, BLOCK), k


def test_R33_R34_on_a_conditional_result():
    v = rv(Status.CONDITIONAL, "14c", "conditional", NAME, attributed=True, axioms=("propext",))
    k = cli._kernel_json(outcome(v, reassembly=(REASM, BLOCK), olean_sha256="d" * 64), None)
    assert (k["proved"], k["kernel_checked"], k["kernel"]["tie"], k["aux_lemma"], k["lean_block"]) == \
        (False, True, "MATCH", None, BLOCK), k


def test_R33_R34_control_kernel_checked_and_gate_error_as_today():
    k = cli._kernel_json(outcome(CHECKED), None)
    g = cli._kernel_json(outcome(rv(Status.GATE_ERROR, "12", "audit", "x")), None)
    assert (k["kernel"]["tie"], k["aux_lemma"]) == ("MATCH", BLOCK) and g["kernel"]["tie"] is None


# ---------------------------------------------------------------- R-15 (A-3): each line's own input hash
def test_R15_each_object_carries_its_own_goals_input_hash():
    P = _P()
    h1, h2 = P.input_sha256("u + 1", ["u"], "G1"), P.input_sha256("u + 2", ["u"], "G2")
    o1 = cli._kernel_json(outcome(CHECKED, provenance=P.rendered(renderer="R2", renderer_digest=D, input_sha256=h1,
                                                                   typed_operations=0, rendered_operations=0)), None)
    o2 = cli._kernel_json(outcome(CHECKED, provenance=P.rendered(renderer="R2", renderer_digest=D, input_sha256=h2,
                                                                   typed_operations=0, rendered_operations=0)), None)
    assert (o1["kernel"]["provenance"]["input_sha256"], o2["kernel"]["provenance"]["input_sha256"]) == (h1, h2)


# ---------------------------------------------------------------- R-42 (v0.5 m-1): the strict reader on the two counts
COUNT_KEYS = ("typed_operations", "rendered_operations")
R42 = ([(k, v) for k in COUNT_KEYS for v in (-1, 1.0, "1", True, None)] + [(k, "MISSING") for k in COUNT_KEYS]
       + [("typed_operation_vanished", False)])


@pytest.mark.parametrize("key,value", R42, ids=[f"{k}={v!r}" for k, v in R42])
def test_R42_the_reader_takes_the_two_counts_only_as_non_negative_ints_and_no_derived_key(key, value):
    o = _p4()
    prov = o["kernel"]["provenance"]
    if value == "MISSING":
        del prov[key]
    else:
        prov[key] = value
    with pytest.raises(_J().ProveJsonRefused):
        _J().read_prove_json(o)


@pytest.mark.parametrize("typed,rendered", [(0, 0), (3, 3), (0, 3), (2, 1)])
def test_R42_control_non_negative_int_counts_read(typed, rendered):
    o = _p4()
    o["kernel"]["provenance"].update(typed_operations=typed, rendered_operations=rendered)
    assert _J().read_prove_json(o)["kernel"]["provenance"]["typed_operations"] == typed


# ---------------------------------------------------------------- R-23 (Q-7, A-4): the tactic's version 3
@pytest.mark.parametrize("status", ["NOT_TIED", "KERNEL_REJECTED", "CONDITIONAL", "SOMETHING_NEW"])
def test_R23_version_3_fails_closed_on_every_status_but_kernel_checked(status):
    from telperion import tactic
    k = _p4("KERNEL_CHECKED")
    k["verdict"], k["proved"], k["certificate_emitted"] = status, False, True
    r = tactic.v3_from_prove4(k)
    assert (r["version"], r["proved"], r["verdict"], r["kernel_checked"], r["aux_lemma"], r["theorem"]) == \
        (3, False, status, False, None, None), r


def test_R23_version_3_on_kernel_checked():
    from telperion import tactic
    r = tactic.v3_from_prove4(_p4())
    assert (r["version"], r["proved"], r["verdict"], r["kernel_checked"]) == (3, True, "KERNEL_CHECKED", True), r


# ---------------------------------------------------------------- R-24: the readers of kernel_checked, and the words
def test_R24_the_readers_of_kernel_checked_and_the_mcp_words():
    import pathlib
    import telperion
    src = pathlib.Path(telperion.__file__).parent
    readers = sorted(str(p.relative_to(src)) for p in src.rglob("*.py") if "kernel_checked" in p.read_text())
    # moved at GREEN: the strict reader names the key once, in its key set, and reads no value of it
    assert readers == ["cli.py", "kernel/prove_json.py", "mcp_server.py", "tactic.py"], readers
    from telperion.kernel import prove_json
    lines = [ln for ln in inspect.getsource(prove_json).splitlines() if "kernel_checked" in ln]
    assert len(lines) == 1 and "certificate_emitted" in lines[0] and "kernel_checked" in prove_json.TOP_KEYS, lines
    # read by path, as the readers above are: importing mcp_server needs mcp, which a run without it (CI's 3.11 jobs,
    # the suite's blocked form) does not have (bb's ruling b77032ae, item 2)
    doc = " ".join((src / "mcp_server.py").read_text(encoding="utf-8").split())
    assert "kernel-checked only when kernel_checked is true" not in doc
    assert "the result is an unconditional answer only when proved is true" in doc


# ---------------------------------------------------------------- R-6 (p-1, s-3): a caller cannot set the kind
def test_R6_control_the_prove_command_has_no_provenance_flag(capsys):
    with pytest.raises(SystemExit) as ei:
        cli.main(["prove", "u + 1", "--symbols", "u", "--kernel", "--provenance", "card"])
    assert ei.value.code == 2


def test_R6_control_a_goals_line_with_an_extra_key_is_refused(tmp_path, monkeypatch, capsys):
    from telperion.kernel import pipeline as Pl
    monkeypatch.setattr(Pl.KernelPipeline, "prove", staticmethod(lambda *a, **k: pytest.fail("the pipeline ran")))
    g = tmp_path / "goals.jsonl"
    g.write_text(json.dumps({"expression": "u + 1", "symbols": "u", "name": "G", "provenance": "card"}) + "\n")
    assert cli.main(["prove", "--kernel", "--goals", str(g), "--json"]) == 10


def test_R6_control_the_mcp_worker_request_with_an_extra_key_is_refused():
    import io
    line = json.dumps({"expression": "u + 1", "symbols": "u", "name": "G", "provenance": "card"}).encode() + b"\n"
    with pytest.raises(ValueError):
        mcp_kernel.read_request(io.BytesIO(line))


def test_R6_discharge_json_ignores_a_provenance_key_and_it_appears_nowhere(monkeypatch):
    from telperion import tactic
    seen = {}

    def fake(target, symbols, name, *, lock=None, **kw):
        seen["args"] = (target, symbols, name, kw)
        return _p4()
    monkeypatch.setattr(cli, "kernel_prove_json", fake)
    req = {"target": "u + 1", "symbols": "u", "kernel": True, "provenance": {"kind": "card", "signer": "zz-planted"}}
    resp = json.loads(tactic.discharge_json(json.dumps(req)))
    assert resp["kernel"]["provenance"]["kind"] == "rendered" and "zz-planted" not in json.dumps(resp)
    assert resp["version"] == 3 and "provenance" not in repr(seen["args"])


def test_R6_an_environment_variable_cannot_set_the_kind(monkeypatch):
    import sympy as sp
    from telperion.kernel import pipeline as Pl
    monkeypatch.setenv("TELPERION_PROVENANCE", "card")
    u = sp.Symbol("u", nonnegative=True)
    out = Pl.ProveOutcome(final=None)
    unit = Pl.ProveUnit(name="g", expression="1 + u", expr=1 + u, symbols=(u,), namespace=None, rungs=lambda ns: iter(()))
    Pl._input(unit, out)
    assert out.provenance.kind == "rendered" and out.hypotheses == () and "card" not in repr(out.provenance)
