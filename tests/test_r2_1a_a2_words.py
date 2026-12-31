"""R2-1a a-2 RED (WORD R2-A2-6): the conditional words and the prove/4 object. arch R2_1A_A2_NOTE v0.4 (698a112e)
3.4 (the user's entries 25 and 26) and bb's A1-6 n-1: a-1's writer puts a null fingerprint and a null registry digest
beside each name, which the strict reader refuses for a non-empty list; a-2 fills both from the pinned registry, and
a writer-made CONDITIONAL object passes read_prove_json. Rows written before any code; fixture registries only; no
Lean. The rows that wait for another step are registered here and NOT run (A2-12's binder reading, row 13's run
shape, A2-31's label half).

Some rows here pin the registry with pin_to(..., soft=True): before the code exists they run without it, so each
fails (or passes) on what it asserts about the object, not on a missing module."""
from __future__ import annotations

import copy

import pytest

from a2_registry_fixtures import (CONJ, CONJ_TEXT, ENV_A, ENV_B, FP_A, FP_B, LIT, Entry, digest_of, pin_to,
                                  repository_source, two_entry_registry)
from telperion import cli
from telperion.trust.claims import Status
from test_k2_cli import BLOCK, CHECKED, REASM, outcome, rv
from test_r2_1a_a1_object import _p4


def _J():
    from telperion.kernel import prove_json
    return prove_json


def _P():
    from telperion.trust import provenance
    return provenance


def _cond_outcome(names=(LIT,), env=ENV_A):
    P = _P()
    v = rv(Status.CONDITIONAL, "14c", "conditional", ", ".join(names), attributed=True, axioms=("propext",))
    prov = P.card(card_sha256="5" * 64, text_sha256="6" * 64, fingerprint="f" * 64, env_digest=env,
                  signer="role:user")
    return outcome(v, reassembly=(REASM, BLOCK), olean_sha256="d" * 64, trusted_env_sha256=env,
                   statement_fingerprint="f" * 64, provenance=prov, hypotheses=tuple(names), found=tuple(names))


# ---------------------------------------------------------------- row 10 with bb's A1-6 n-1: the writer fills both
def test_A2_10_a_writer_made_conditional_object_passes_the_strict_reader(tmp_path, monkeypatch):
    root = two_entry_registry(tmp_path / "reg")
    pin_to(monkeypatch, root, soft=True)
    obj = cli._kernel_json(_cond_outcome((LIT, CONJ)), None)
    got = _J().read_prove_json(obj)
    assert got["verdict"] == "CONDITIONAL"
    assert obj["kernel"]["hypotheses"] == {"registry_digest": digest_of(root),
                                           "names": [{"name": LIT, "fingerprint": FP_A},
                                                     {"name": CONJ, "fingerprint": FP_A}]}


def test_A2_10_the_fingerprint_is_the_pair_of_the_outcomes_env(tmp_path, monkeypatch):
    root = tmp_path / "reg"
    Entry(pairs=((ENV_A, FP_A), (ENV_B, FP_B)), signed=((ENV_A, FP_A), (ENV_B, FP_B))).write(root)
    pin_to(monkeypatch, root, soft=True)
    obj = cli._kernel_json(_cond_outcome((LIT,), env=ENV_B), None)
    assert obj["kernel"]["hypotheses"]["names"] == [{"name": LIT, "fingerprint": FP_B}]


def test_A2_10_control_an_empty_list_is_written_null_and_empty_as_today():
    prov = _P().rendered(renderer="R2", renderer_digest="d" * 64, input_sha256="a" * 64, typed_operations=0,
                         rendered_operations=0)          # as pipeline._input states it (a-1); RED run 1 lacked it
    obj = cli._kernel_json(outcome(CHECKED, provenance=prov, found="guards"), None)
    assert obj["kernel"]["hypotheses"] == {"registry_digest": None, "names": []}
    assert _J().read_prove_json(obj)["verdict"] == "KERNEL_CHECKED"


@pytest.mark.parametrize("case", ["a-name-not-in-the-registry", "an-env-with-no-pair"])
def test_A2_10_guard_a_name_that_does_not_resolve_never_gives_an_object_the_reader_takes(tmp_path, monkeypatch, case):
    pin_to(monkeypatch, two_entry_registry(tmp_path / "reg"), soft=True)
    names, env = (("TEST-NOPE.v1",), ENV_A) if case == "a-name-not-in-the-registry" else ((LIT,), ENV_B)
    try:
        obj = cli._kernel_json(_cond_outcome(names, env=env), None)
    except ValueError:                       # RegistryRefused is a ValueError: a writer that refuses is fail-closed
        return
    with pytest.raises(_J().ProveJsonRefused):
        _J().read_prove_json(obj)


# ---------------------------------------------------------------- A2-31 (entries 25, 26): names resolve, or no record
def _cond_obj(root, *, name=LIT, fp=FP_A, digest=None, env=ENV_A):
    o = _p4("CONDITIONAL", prov={"kind": "card", "card_sha256": "5" * 64, "text_sha256": "6" * 64,
                                 "fingerprint": "f" * 64, "env_digest": env, "signer": "role:user"},
            names=(name,), env=env)
    o = copy.deepcopy(o)
    o["kernel"]["hypotheses"] = {"registry_digest": digest_of(root) if digest is None else digest,
                                 "names": [{"name": name, "fingerprint": fp}]}
    return o


RECORD_REFUSALS = {
    "a-name-not-in-the-registry": dict(name="TEST-NOPE.v1"),
    "a-digest-not-the-pin": dict(digest="1" * 64),
    "a-fingerprint-not-the-entrys-pair": dict(fp=FP_B),
    "an-env-with-no-pair": dict(env=ENV_B),
}


@pytest.mark.parametrize("case", list(RECORD_REFUSALS))
def test_A2_31_the_conditional_record_refuses_a_name_that_does_not_resolve_at_the_pinned_digest(
        tmp_path, monkeypatch, case):
    root = two_entry_registry(tmp_path / "reg")
    pin_to(monkeypatch, root, soft=True)
    o = _cond_obj(root, **RECORD_REFUSALS[case])
    assert _J().read_prove_json(o)["verdict"] == "CONDITIONAL"     # the reader reads the form only (h-2)
    assert not _P().conditional_record_ok(o), case                 # the record resolves the names (entries 25, 26)


def test_A2_31_control_names_that_resolve_at_the_pinned_digest_make_the_record(tmp_path, monkeypatch):
    root = two_entry_registry(tmp_path / "reg")
    pin_to(monkeypatch, root, soft=True)
    assert _P().conditional_record_ok(_cond_obj(root))


def test_A2_31_the_record_on_mains_empty_registry_takes_no_conditional_object(tmp_path):
    o = _cond_obj(two_entry_registry(tmp_path / "reg"))
    assert not _P().conditional_record_ok(o)


@pytest.mark.skip(reason="REGISTERED, NOT YET RUNNABLE (entries 25, 26; v0.4 3.4): the label half. A CONDITIONAL "
                         "label prints the names a door declared, and R2's door declares none, ever. The row runs with "
                         "the first door whose statements carry names (a-3's kind, a-7's card door): a name that does "
                         "not resolve at the pinned digest is INPUT_REFUSED before anything runs, so no label prints it.")
def test_A2_31_label_half_a_name_that_does_not_resolve_is_refused_before_any_label():
    raise AssertionError("registered, not run")


# ---------------------------------------------------------------- rows registered for other steps
@pytest.mark.skip(reason="REGISTERED, NOT RUN (no Lean; v0.1 2.4, v0.2 3, row 12): the binder reading on the "
                         "registry's own Props at the Lean block. Each shape planted in a fake reading is found ([Fact "
                         "P], a class with a Prop field, a subtype, a structure with a proof field, PLift P, a "
                         "definition, an arrow in the conclusion); an inner Prop that is neither a declared guard nor "
                         "the declared conjecture refuses the entry; control: the declared ones only. The judge's half "
                         "(declared against found, row 14h) is a-1's and runs today.")
def test_A2_12_binder_reading_finds_every_shape_on_the_registrys_own_props():
    raise AssertionError("registered, not run")


@pytest.mark.skip(reason="REGISTERED, NOT YET RUNNABLE (v0.1 5.1, row 13): C-2's run shape is a schema change of "
                         "prove/4's reader, /5 unless R2-1a's steps merge together (the ruling (i) of WORD R2-A2-2), "
                         "and a-2 is now its own branch. It lands with the first code that writes a run record: a "
                         "not_run record keeps the label's clause; a run record's fields are validated; an unknown "
                         "state is refused; control: three run records, and the clause gone.")
def test_A2_13_the_c2_records_run_shape():
    raise AssertionError("registered, not run")


def test_A2_13_guard_today_a_run_record_is_still_refused_by_the_reader():
    o = _p4("CONDITIONAL", prov={"kind": "card", "card_sha256": "5" * 64, "text_sha256": "6" * 64,
                                 "fingerprint": "f" * 64, "env_digest": ENV_A, "signer": "role:user"},
            names=(LIT,))
    o["kernel"]["conditional"]["refutation_attempts"] = {"state": "run"}
    with pytest.raises(_J().ProveJsonRefused):
        _J().read_prove_json(o)


def test_A2_30_conjecture_names_resolve_like_literature_names(tmp_path, monkeypatch):
    root = tmp_path / "reg"
    Entry(name=CONJ, kind="CONJECTURE", lean_text=CONJ_TEXT, source=repository_source()).write(root)
    pin_to(monkeypatch, root, soft=True)
    assert _P().conditional_record_ok(_cond_obj(root, name=CONJ))


# ---------------------------------------------------------------- A2-35 (bb Q-4, RED3): one signer rule, D-c's
OTHER_SIGNERS = ["role:bb", "role:test", "role:reviewer", "key:" + "f" * 64, "key:" + "0" * 16]


def _card_fields(signer):
    return dict(card_sha256="5" * 64, text_sha256="6" * 64, fingerprint="f" * 64, env_digest=ENV_A, signer=signer)


@pytest.mark.parametrize("signer", OTHER_SIGNERS)
def test_A2_35_the_card_constructor_refuses_a_signer_that_is_not_role_user(signer):
    with pytest.raises(ValueError, match="signer"):
        _P().card(**_card_fields(signer))


@pytest.mark.parametrize("signer", OTHER_SIGNERS)
def test_A2_35_the_strict_reader_refuses_a_card_provenance_whose_signer_is_not_role_user(signer):
    o = _p4(prov={"kind": "card", **_card_fields(signer)})
    with pytest.raises(_J().ProveJsonRefused, match="signer"):
        _J().read_prove_json(o)


def test_A2_35_control_role_user_is_taken_by_the_constructor_and_the_reader():
    P = _P()
    assert P.card(**_card_fields("role:user")).data["signer"] == "role:user"
    assert _J().read_prove_json(_p4(prov={"kind": "card", **_card_fields("role:user")}))["verdict"] == "KERNEL_CHECKED"


def test_A2_35_one_rule_in_one_place_the_registry_takes_provenances():
    from pathlib import Path

    from telperion.trust import registry as R
    P = _P()
    assert R.SIGNERS is P.SIGNERS and tuple(P.SIGNERS) == ("role:user",)
    src = Path(R.__file__).read_text(encoding="utf-8")
    assert "signer_problem" in src and "role:" not in src.replace('"role:user"', "")
    assert P.signer_problem("role:user") is None and P.signer_problem("role:bb")
