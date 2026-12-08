"""K-4 K4-5c: one symbol-name check on every door that builds symbols (O14_NOTE v0.2 13887e85 section 2.3; bb's review
58ff3e9c: c-1, s-1, s-2, s-3). No Lean; the --kernel rows run on k4_world's fake, and nothing is built.

`parsing.check_symbols(names)` checks each name with trust.names.check_name: one component, non-empty, appearing once,
not True, False or None. A str is checked after .strip(); a sympy Symbol by its .name; anything else (a bool included)
is refused by type. A refusal is ExpressionRefused `the symbols: ...`. The callers are parse_goal (plain prove,
`prove --json`, --kernel, each --goals line), tactic._resolve_symbols (discharge v1, for str and for Symbol objects),
and the MCP tools prove_goal and discharge_goal. validate_input is unchanged (c-1); K5c-3 holds the two rules
together. s-2: an empty symbol string was refused at the base (prove: 10; discharge: a ValueError) and still is; an
empty Symbol sequence at the API (discharge(2, ())) was accepted and still is."""
from __future__ import annotations

import json

import pytest
import sympy as sp

from telperion import cli
from telperion import prove as prove_mod
from telperion import tactic

from k4_world import BatchWorld, gev

U = sp.Symbol("u", nonnegative=True)


class _Lazy:
    """parsing.check_symbols at first use, so that at RED each test fails, not the collection."""

    def __getattr__(self, attr):
        from telperion import parsing
        return getattr(parsing, attr)


PARSING = _Lazy()

#: B-1..B-7 (section 2.3), each as the --symbols string (beside u where the form allows) and as Symbol objects
BAD = {
    "B1_injection": ("u,v) (h : False", (U, sp.Symbol("v) (h : False", nonnegative=True))),
    "B2_twice": ("u,u", (U, U)),
    "B3_empty_item": ("u,", (U, sp.Symbol("", nonnegative=True))),
    "B4_digit_first": ("u,1u", (U, sp.Symbol("1u", nonnegative=True))),
    "B5_True": ("u,True", (U, sp.Symbol("True", nonnegative=True))),
    "B6_None": ("u,None", (U, sp.Symbol("None", nonnegative=True))),
    "B7_newline": ("u,u\nh", (U, sp.Symbol("u\nh", nonnegative=True))),
}
DOORS = ("prove", "prove_json", "kernel", "discharge_str", "discharge_symbols")


@pytest.fixture(autouse=True)
def _env(monkeypatch):
    monkeypatch.setenv("TELPERION_KERNEL_LEDGER", "off")


@pytest.fixture
def world(monkeypatch, tmp_path):
    w = BatchWorld(monkeypatch, tmp_path)
    monkeypatch.setattr(prove_mod, "kernel_rungs", lambda expr, syms, name: w.source(name, [gev(name)]))
    return w


# ---------------------------------------------------------------- K5c-1 the function
REFUSED = {"B1": "v) (h : False", "B2": None, "B3": "", "B4": "1u", "B5": "True", "B6": "None", "B7": "u\nh",
           "False": "False", "underscore": "_u", "keyword": "theorem", "bool": True, "int": 3}
ACCEPTED = {"u": (["u"], ("u",)), "xy": (["x", "y"], ("x", "y")), "a1_b": (["a1_b"], ("a1_b",)),
            "spaces": ([" u ", " v"], ("u", "v"))}


@pytest.mark.parametrize("case", list(REFUSED) + list(ACCEPTED))
def test_check_symbols(case):
    if case in ACCEPTED:
        names, want = ACCEPTED[case]
        assert PARSING.check_symbols(names) == want
        return
    names = ["u", "u"] if case == "B2" else ["u", REFUSED[case]]
    with pytest.raises(PARSING.ExpressionRefused) as e:
        PARSING.check_symbols(names)
    assert str(e.value).startswith("the symbols:")


# ---------------------------------------------------------------- K5c-2 the doors (+ s-2's empty row)
def _cli(argv, capsys):
    rc = cli.main(argv)
    o = capsys.readouterr()
    return rc, o.out, o.err


def _door(door, syms_str, syms_obj, world, capsys, target="1 + u"):
    """(kind, value): ("rc", (rc, out, err)) for the prove doors; ("raised", exc) or ("returned", resp) for
    discharge."""
    if door == "prove":
        return "rc", _cli(["prove", target, "--symbols", syms_str], capsys)
    if door == "prove_json":
        return "rc", _cli(["prove", target, "--symbols", syms_str, "--json"], capsys)
    if door == "kernel":
        return "rc", _cli(["prove", target, "--symbols", syms_str, "--name", "ga", "--kernel", "--json"], capsys)
    try:
        if door == "discharge_str":
            return "returned", tactic.discharge(target, syms_str)
        return "returned", tactic.discharge(sp.sympify(target, locals={"u": U}), syms_obj)
    except Exception as exc:                            # noqa: BLE001 -- the test reads which
        return "raised", exc


@pytest.mark.parametrize("door", DOORS)
@pytest.mark.parametrize("case", list(BAD))
def test_doors_refuse_bad_symbols(case, door, world, capsys):
    s, objs = BAD[case]
    kind, got = _door(door, s, objs, world, capsys)
    if kind == "rc":
        rc, out, err = got
        detail = json.loads(out)["detail"] if door == "kernel" else err
        assert rc == 10 and world.builds == [], (rc, detail[:200])
        if door == "kernel":
            assert json.loads(out)["verdict"] == "INPUT_REFUSED"
        else:
            assert out == "" and "INPUT_REFUSED" in err and "the symbols:" in err, err[:200]
    else:
        assert kind == "raised" and isinstance(got, PARSING.ExpressionRefused), (kind, str(got)[:200])
        assert str(got).startswith("the symbols:")


@pytest.mark.parametrize("door", DOORS)
def test_empty_symbols_same_as_base(door, world, capsys):
    """bb s-2: at the base `--symbols ""` was refused on every prove door (10) and discharge(..., "") raised a
    ValueError; an empty Symbol sequence at the API was accepted. Each stays so (the message may change)."""
    target = "2" if door == "discharge_symbols" else "1 + u"
    kind, got = _door(door, "", (), world, capsys, target=target)
    if kind == "rc":
        rc, out, err = got
        assert rc == 10 and world.builds == []
        assert (json.loads(out)["verdict"] if door == "kernel" else err.split(" - ")[0]) in (
            "INPUT_REFUSED", "telperion: INPUT_REFUSED")
    elif door == "discharge_str":
        assert kind == "raised" and isinstance(got, ValueError)
    else:
        assert kind == "returned" and got["verdict"] == "PROVED"


# ---------------------------------------------------------------- K5c-2m the MCP tools
@pytest.mark.parametrize("tool", ["prove_goal", "discharge_goal"])
@pytest.mark.parametrize("case", list(BAD) + ["B8_empty"])
def test_mcp_tools_refuse_bad_symbols(case, tool, monkeypatch):
    """Each tool refuses by its own call, before parsing or proving (bb s-3: a plant on either call site fails its
    rows): what it would call next raises AssertionError here."""
    pytest.importorskip("mcp")
    from telperion import mcp_server as S

    def reached(*a, **kw):
        raise AssertionError("the tool went past its symbol check")
    monkeypatch.setattr(prove_mod, "prove_goal", reached)
    monkeypatch.setattr(tactic, "discharge", reached)
    s = "" if case == "B8_empty" else BAD[case][0]
    if tool == "prove_goal":                            # O-14 (a-5): prove_goal returns the INPUT_REFUSED line now
        text = S.prove_goal("1 + u", s)
        assert text.startswith("telperion: INPUT_REFUSED") and "the symbols:" in text, text
        return
    with pytest.raises(ValueError) as e:
        getattr(S, tool)("1 + u", s)
    if case != "B8_empty":                              # s-2: the empty row was refused at the base too
        assert isinstance(e.value, PARSING.ExpressionRefused) and str(e.value).startswith("the symbols:")


# ---------------------------------------------------------------- K5c-3 the two rules agree (c-1)
AGREE = ["u", "x", "a1_b", "U2", "v) (h : False", "1u", "_u", "u.v", "theorem", "sorry", "__X__", "u\nh", "", "u v",
         "α", "x'", "True", "False", "None", "Prop", "this", "_root_"]


def test_rules_agree():
    from telperion.kernel.validate import validate_input
    diff = set()
    for n in AGREE:
        try:
            PARSING.check_symbols([n])
            ours = True
        except PARSING.ExpressionRefused:
            ours = False
        try:
            validate_input("goal", [n], None)
            theirs = True
        except ValueError:
            theirs = False
        if ours != theirs:
            diff.add(n)
    assert diff == {"True", "False", "None"}
