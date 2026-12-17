"""Make tests/fixtures/o8_triage_pin.json: prove2me.triage's emitter registry as main 2fabd91a (the EAGER init) gave it.

Run ONCE, against main's source tree (bb's r-1 for C-4: on main, `import telperion` had loaded every module before
triage's subclass walk), with the suite's interpreter:
    python -B tests/fixtures/make_o8_triage_pin.py <main's src dir> <main's commit>
Like o8_export_pin.json, the pin is main's and is never regenerated from a later tree.
"""
from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

OUT = Path(__file__).with_name("o8_triage_pin.json")
CODE = ("import json; from telperion.prove2me.triage import registry_class_names, coverage_report\n"
        "names = sorted(registry_class_names()); rep = coverage_report()\n"
        "print(json.dumps({'registry_class_names': names, 'unknown_rule_classes': rep['unknown_rule_classes'],\n"
        "                  'unmatched_registry_classes': rep['unmatched_registry_classes'],\n"
        "                  'import_failures': [m for m, _ in rep['import_failures']]}))")


def main() -> None:
    src, commit = Path(sys.argv[1]).resolve(), sys.argv[2]
    r = subprocess.run([sys.executable, "-B", "-c", CODE], capture_output=True, text=True, check=True,
                       env={**os.environ, "PYTHONPATH": str(src), "PYTHONDONTWRITEBYTECODE": "1"})
    pin = {"generated_at_commit": commit,
           "init_md5": hashlib.md5((src / "telperion" / "__init__.py").read_bytes()).hexdigest(),
           "triage_md5": hashlib.md5((src / "telperion" / "prove2me" / "triage.py").read_bytes()).hexdigest(),
           "python": sys.version.split()[0],
           **json.loads(r.stdout.strip().splitlines()[-1])}
    OUT.write_text(json.dumps(pin, indent=1) + "\n", encoding="utf-8")
    print(f"{OUT.name}: {len(pin['registry_class_names'])} registry classes, "
          f"{len(pin['unknown_rule_classes'])} unknown rule classes, "
          f"{len(pin['unmatched_registry_classes'])} unmatched, {len(pin['import_failures'])} import failures")


if __name__ == "__main__":
    main()
