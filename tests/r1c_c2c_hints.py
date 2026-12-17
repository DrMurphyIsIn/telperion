"""R1C C-2c (bb's c2c-1): a version-stable rendering of typing.get_type_hints for the dataclasses C-2c moves out of
certify.py, shared by the record's maker (tests/fixtures/r1c_c2c_premove/make_type_hints_record.py) and the rows.

Not a test file. The rendering names a class as "module.qualname", except a class C-2c moves, which renders as
"MOVED:<qualname>" (its module is the one thing c2c-2 says changes); a union renders as Union[...] of its sorted
parts (3.11's types.UnionType and 3.14's typing.Union alike); a generic as origin[args]; Ellipsis as "...". So the
record taken on the pre-move tree compares equal on the post-move tree in every CI job.

Retaken at C-9's tip 0fb53118 (bb's ruling on the retake list, e889bd47): the moved classes now include the cache
item's CertifierInconsistencyError."""
from __future__ import annotations

import types
import typing

MOVED_CLASSES = ("CertificationError", "CertifierInconsistencyError", "PolyaCertificate", "BilinearDecomposition",
                 "CertifiedInstance", "CertifiedFamily", "_Guard")
DATACLASSES = ("PolyaCertificate", "BilinearDecomposition", "CertifiedInstance", "CertifiedFamily")


def render(tp) -> str:
    if tp is Ellipsis:
        return "..."
    if tp is type(None):
        return "None"
    origin = typing.get_origin(tp)
    if origin in (typing.Union, getattr(types, "UnionType", typing.Union)):
        return "Union[" + ", ".join(sorted(render(a) for a in typing.get_args(tp))) + "]"
    if origin is not None:
        return f"{render(origin)}[{', '.join(render(a) for a in typing.get_args(tp))}]"
    if isinstance(tp, type):
        if tp.__module__.startswith("telperion.") and tp.__qualname__ in MOVED_CLASSES:
            return f"MOVED:{tp.__qualname__}"
        return f"{tp.__module__}.{tp.__qualname__}"
    return repr(tp)


def hints(cls) -> dict:
    return {k: render(v) for k, v in typing.get_type_hints(cls).items()}
