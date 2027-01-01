"""The landrun-compatible front for the door (Track B, B-3; the sandbox note's section 4): its mapping only.

Comparator runs its children through the program COMPARATOR_LANDRUN names, with landrun's flags. This module maps those
flags onto the door's terms: `--ro P` and `--rox P` become read-only roots, `--rw P` and `--rwx P` writable places,
`--env NAME=VALUE` an allowed variable, and everything after the first `--` is the command, kept exactly, later `--`
included. It has no caller in B-3; the island replay (P1) and prove2me (P14) use it in B-4. It runs nothing.
"""
from __future__ import annotations

_RO = ("--ro", "--rox")
_RW = ("--rw", "--rwx")


def landrun_to_door(args: list[str]) -> dict:
    """{"ro": [...], "rw": [...], "env": {...}, "argv": [...]} from landrun's command line."""
    out: dict = {"ro": [], "rw": [], "env": {}, "argv": []}
    i = 0
    while i < len(args):
        a = args[i]
        if a == "--":
            out["argv"] = list(args[i + 1:])
            break
        if a in _RO + _RW + ("--env",):
            if i + 1 >= len(args):
                raise ValueError(f"{a} needs a value")
            v = args[i + 1]
            if a in _RO:
                out["ro"].append(v)
            elif a in _RW:
                out["rw"].append(v)
            else:
                name, sep, value = v.partition("=")
                if not sep or not name:
                    raise ValueError(f"--env needs NAME=VALUE, not {v!r}")
                out["env"][name] = value
            i += 2
            continue
        raise ValueError(f"an unknown landrun flag: {a!r}")
    return out
