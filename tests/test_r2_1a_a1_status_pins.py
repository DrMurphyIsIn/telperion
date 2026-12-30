"""R2-1a a-1, after the merge of main (WORD R2-A1-11; bb's ruling cdcce7a4, item 1): every `len(Status) == N` pin in
tests/ has N equal to len(Status), so no copy of the count can drift again.

B-4's W-C2 (tests/test_b4_words.py) pinned 10 statuses; a-1 added CONDITIONAL and STATEMENT_UNSIGNED and moved its
own pins to 12. The two met only at the merge of main into telperion/r2-1a (f09126c0), where the suite caught it. This
is a source read over the test files (the pin written either way round); its control is a planted file with a wrong
N, and the read must find at least one pin, so it cannot pass on nothing. No Lean."""
from __future__ import annotations

import re
from pathlib import Path

from telperion.trust.claims import Status

TESTS = Path(__file__).resolve().parent
_PIN = re.compile(r"len\(\s*Status\s*\)\s*==\s*(\d+)|(\d+)\s*==\s*len\(\s*Status\s*\)")


def status_count_pins(files) -> list[tuple[str, int, int]]:
    """(file name, line, N) for every `len(Status) == N`, or the same written the other way round, in `files`."""
    out = []
    for f in files:
        for n, line in enumerate(Path(f).read_text(encoding="utf-8").splitlines(), 1):
            for m in _PIN.finditer(line):
                out.append((Path(f).name, n, int(m.group(1) or m.group(2))))
    return out


def test_every_status_count_pin_in_tests_is_the_count():
    pins = status_count_pins(sorted(TESTS.rglob("*.py")))
    assert pins, "no pin found: the read would pass on nothing"
    wrong = [p for p in pins if p[2] != len(Status)]
    assert wrong == [], f"there are {len(Status)} statuses; these pins say otherwise: {wrong}"


def test_control_a_planted_wrong_count_is_caught(tmp_path):
    f = tmp_path / "test_planted.py"
    wrong = len(Status) - 2
    f.write_text("def test_x():\n    assert len(" + "Status) == " + str(wrong) + "\n"
                 + "    assert " + str(wrong) + " == len(" + "Status)\n", encoding="utf-8")
    assert status_count_pins([f]) == [("test_planted.py", 2, wrong), ("test_planted.py", 3, wrong)]
