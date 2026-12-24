"""No internal plan label in the text a user reads from the CLI (item (C); bb R-431, R-454, R-463, R-465;
K_LABELS_TABLE v0.2 and MESSAGES_TABLE v0.1).

A plan label (a stage of the development plan such as K-4, a decision id such as D-K5-1, an internal name such as
Door B) means nothing to a user of the tool, and "until K-n" tells the user a fix is coming. This row holds:
- EVERY help text: the root parser and every subparser, walked from the parser main() builds (the parse is caught,
  so no command runs). Each field is read alone: the description, the epilog, each argument's help, and each
  add_parser help= (which argparse prints in the PARENT's command list). No field holds the K pattern, the G pattern
  (a gate id such as G-7) or a named label. The failure names "<command> / <field>", never the text.
- The seven printed messages the item reworded. Each is driven down its own refusal path, and asserts its new words
  and the absence of every label. There is no m5: the fifth message of the table, the JSON label that
  kernel/verdict.py writes, is backlog row 85, not this item.
Its limits:
- docstrings, comments, and the Lean comments in generated scripts are not read (backlog row 84);
- the JSON label that kernel/verdict.py writes is out of this item's scope (backlog row 85);
- a message not listed here is not read; the walk reads only help.
"""
from __future__ import annotations

import argparse
import re

import pytest

from telperion import islands
from telperion import parsing as parsing_mod
from telperion.cli import main
from telperion.kernel.composite import render_composite

#: The wide K form (K-4, K-5, K3-6b, K5-1, ...), the G form of the gate ids (G-7, G4-2, ...; bb R-494 r-1) and the
#: named labels outside both (G7-S, whose letter part the G form does not match, is in NAMED).
K_PATTERN = re.compile(r"(?<![A-Za-z0-9])K\d*-\d+[A-Za-z0-9]*")
G_PATTERN = re.compile(r"(?<![A-Za-z0-9])G\d*-\d+[A-Za-z0-9]*")
NAMED = ("G7-S", "Door B", "D-K5")


def plan_labels(text: str) -> list:
    """The plan labels in *text* (whitespace collapsed first)."""
    t = re.sub(r"\s+", " ", text or "")
    return K_PATTERN.findall(t) + G_PATTERN.findall(t) + [n for n in NAMED if n in t]


def help_fields(parser: argparse.ArgumentParser, name: str):
    """(command, field, text) for every help field of *parser* and its subparsers."""
    yield name, "description", parser.description
    yield name, "epilog", parser.epilog
    for act in parser._actions:
        if isinstance(act, argparse._SubParsersAction):
            helps = {ca.dest: ca.help for ca in act._choices_actions}
            for n, sp in act.choices.items():
                yield f"{name} {n}", f"add_parser help= (in `{name} --help`)", helps.get(n)
                yield from help_fields(sp, f"{name} {n}")
        else:
            yield name, "argument " + ("/".join(act.option_strings) or act.dest), \
                act.help if isinstance(act.help, str) else None


def labelled_fields(parser: argparse.ArgumentParser, name: str = "telperion") -> list:
    return sorted({f"{c} / {f}" for c, f, t in help_fields(parser, name) if plan_labels(t)})


def _the_cli_parser(monkeypatch) -> argparse.ArgumentParser:
    class _Built(Exception):
        pass

    def _catch(self, *a, **k):
        raise _Built(self)

    monkeypatch.setattr(argparse.ArgumentParser, "parse_args", _catch)
    monkeypatch.setattr(argparse.ArgumentParser, "parse_known_args", _catch)
    with pytest.raises(_Built) as ei:
        main(["--help"])
    return ei.value.args[0]


def test_no_help_text_holds_a_plan_label(monkeypatch):
    root = _the_cli_parser(monkeypatch)
    n = sum(1 for _c, f, _t in help_fields(root, "telperion") if f == "description")
    assert n > 80, f"only {n} help texts read"
    bad = labelled_fields(root)
    assert bad == [], "help fields that hold a plan label: " + "; ".join(bad)


def test_control_the_walk_names_a_planted_label():
    p = argparse.ArgumentParser(prog="t", description="plain words")
    sub = p.add_subparsers()
    s = sub.add_parser("go", help="plain too", description="fixed until K-9")
    s.add_argument("--x", help="through Door B")
    s.add_argument("--y", help="plain")
    assert labelled_fields(p, "t") == ["t go / argument --x", "t go / description"]


# ------------------------------------------------------------------------------------------- the printed messages
def _no_label(text: str, words: str) -> None:
    flat = re.sub(r"\s+", " ", text)
    assert words in flat, "the new words are absent"
    assert plan_labels(flat) == [], "a plan label is in the message"


def test_m1_checks_record_three_json_refusal(tmp_path, capsys):
    from test_missions_checks import _cli_campaign, _write_jsons
    mroot = _cli_campaign(tmp_path)
    paths = _write_jsons(tmp_path)
    rc = main(["mission", "--missions-root", str(mroot), "checks-record", "Demo_ck", "--campaign", "demo",
               "--probe-json", str(paths["probe"])])
    assert rc == 10
    _no_label(capsys.readouterr().err, "no longer writes a record; run `telperion check-built --json`")


def test_m2_record_replay_old_form_refusal(tmp_path, capsys):
    p = tmp_path / "p.json"
    p.write_text("{}", encoding="utf-8")
    rc = main(["island", "record-replay", "demo", "--root", str(tmp_path), "--log", str(p), "--date", "2026-10-31",
               "--comparator-tag", "v4.35.0", "--probe-json", str(p)])
    assert rc == 10
    _no_label(capsys.readouterr().err,
              "the probe/fingerprint JSON form no longer records a replay; run `telperion check-built --json`")


def test_m3_below_floor_island_refusal(tmp_path):
    from test_k5_4a_islands import _record
    with pytest.raises(islands.IslandError) as exc:
        _record(tmp_path, toolchain="leanprover/lean4:v4.34.0-rc2", tag="v4.34.0-rc2")
    _no_label(str(exc.value), "no new record comes from a below-floor toolchain; its earlier record, if any, stays")


def test_m4_record_replay_api_old_form_refusal(tmp_path):
    from test_islands import _island
    root = _island(tmp_path / "repo", replay=None)
    log = tmp_path / "log.txt"
    log.write_text("", encoding="utf-8")
    with pytest.raises(islands.IslandError) as exc:
        islands.record_replay(root, "demo", log=log, date="2026-10-31", comparator_tag="v4.35.0",
                              probe_jsons=["x.json"])
    _no_label(str(exc.value), "no longer records a replay; run `telperion check-built --json`")


def test_m6_size_refusal():
    with pytest.raises(ValueError) as exc:
        # The over-size input is built at run time. It is a test INPUT, not a control expression, so it must not be a
        # string constant of this file: test_k4_0c_bounds reads every string constant under tests/ as its control
        # corpus, which S must pass.
        parsing_mod.check_size("**".join("999"))
    _no_label(str(exc.value), f"by an upper estimate of more than {parsing_mod.CONST_BITS_MAX} bits: ")


def test_m7_form_refusal():
    with pytest.raises(ValueError) as exc:
        parsing_mod.check_size("0x10")
    _no_label(str(exc.value), "a form the size estimate does not cover: ")


def test_m8_composite_wrapped_section_refusal():
    from test_k4_1c_plain import _plan_with_one_wrapped
    with pytest.raises(ValueError) as exc:
        render_composite(_plan_with_one_wrapped("AUDIT"))
    flat = re.sub(r"\s+", " ", str(exc.value))
    _no_label(flat, "belongs to the round's witnessed replay only, never to a composite")
    assert "W-2" not in flat and "sheet v0.3" not in flat, "an internal reference is in the message"
