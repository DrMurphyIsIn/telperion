"""The persistent certification cache: a performance layer that PROPOSES, never an authority.

The 972-cell production family spent most of a 25-minute run on redundant
work: fork workers rebuild cold caches, and the provenance-hash pass re-derives
everything serially.  This cache makes re-certification a read.

Trust note (R1C, the certification-cache item, F-1):
- A cache folder is a directory of files that anyone able to write there can change, so nothing read from it is
  believed as read. A stored certificate is accepted only after it passes the SAME acceptance check a fresh
  certificate passes (certify.polya_pair_certifies), against the CALLING claim: this expression, these symbols. A
  stored refusal is replayed only for the identical call: every input recorded in the entry equals the call's.
- The key and the entry hold every input that decides polya_certify's answer: the expression, the symbols in their
  order with their assumptions (sympy's srepr prints the assumptions as stated), lift_max, the stamp, sympy's version,
  CACHE_FORMAT and a digest of the source of the certifier and the lifting function. A mismatch of any of them is a
  miss.
- Nothing stored is evaluated: a certificate is stored as exact data (exponent tuples and integer or rational
  coefficients), never as text for a parser.
- An entry is written to a temporary file in the same folder and moved into place (the temporary file is removed
  if the write or the move fails). An entry is read only if it is a regular file owned by this process's user and
  not larger than MAX_ENTRY_BYTES (checked before it is parsed); a truncated, malformed, foreign, over-size or
  non-regular entry, or one the acceptance check refuses, is a miss, and it is COUNTED (DiskCache.rejected), so a
  corrupted folder shows. The counts live on the DiskCache object; no door prints them.
- Folders written in the earlier format (before CACHE_FORMAT 2) are left where they are and never read: their keys
  are not the keys this format computes.
"""
from __future__ import annotations

import hashlib
import importlib
import inspect
import json
import os
import re
import stat
import tempfile
from pathlib import Path

import sympy as sp

#: The entry and key format. Bumped by any change to what an entry holds or how the key is formed.
CACHE_FORMAT = 2
#: A certification entry larger than this is refused unread (bb's ruling). The corpus's largest entry is a small
#: fraction of it (measured by its row); a genuine entry above it is only a miss, a cost and never a wrong answer.
MAX_ENTRY_BYTES = 1 << 20

_COEFF = re.compile(r"-?\d+(?:/\d+)?")


class DiskCache:
    """A folder of JSON entries. Counts, readable on the object by whoever holds it (nothing prints them): hits
    (entries returned and not refused by the caller), misses (no entry) and rejected (an entry that was there and was
    refused: not a regular file, not owned by this process's user, over the size bound, unreadable or not a JSON
    object, or refused by the caller through reject())."""

    def __init__(self, directory: Path | str):
        self.dir = Path(directory)
        self.dir.mkdir(parents=True, exist_ok=True)
        self.hits = 0
        self.misses = 0
        self.rejected = 0

    def _path(self, key: str) -> Path:
        return self.dir / f"{key}.json"

    def get(self, key: str, max_bytes: int | None = None):
        """The stored JSON object for `key`, or None. Absent: a miss. Present but refused: rejected, when it is not a
        regular file (a symlink is not followed; a named pipe is opened without blocking, then refused), not owned by
        this process's user (os.getuid(), as the kernel cache checks), larger than `max_bytes` (checked BEFORE it is
        read or parsed), unreadable, or not a JSON object."""
        try:
            fd = os.open(self._path(key), os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)   # a named pipe must not block
        except FileNotFoundError:
            self.misses += 1
            return None
        except OSError:                                  # a symlink entry (ELOOP), or unreadable
            self.rejected += 1
            return None
        data = None
        try:
            st = os.fstat(fd)
            if (stat.S_ISREG(st.st_mode) and st.st_uid == os.getuid()
                    and (max_bytes is None or st.st_size <= max_bytes)):
                with os.fdopen(os.dup(fd), "rb") as fh:
                    data = fh.read() if max_bytes is None else fh.read(max_bytes + 1)
                if max_bytes is not None and len(data) > max_bytes:
                    data = None
        except OSError:
            data = None
        finally:
            os.close(fd)
        value = None
        if data is not None:
            try:
                value = json.loads(data)
            except (ValueError, UnicodeDecodeError, RecursionError):
                value = None
        if not isinstance(value, dict):
            self.rejected += 1
            return None
        self.hits += 1
        return value

    def reject(self) -> None:
        """The caller refused an entry get returned: it counts as rejected, not as a hit."""
        self.hits -= 1
        self.rejected += 1

    def put(self, key: str, value: dict) -> None:
        """Write the entry to a temporary file in the same folder, then move it into place (os.replace), so a reader
        never sees half an entry. On a failed write or move the temporary file is removed and the error raised."""
        data = json.dumps(value)
        fd, tmp = tempfile.mkstemp(dir=self.dir, prefix=".tmp-", suffix=".part")
        try:
            try:
                fh = os.fdopen(fd, "w", encoding="utf-8")
            except BaseException:
                os.close(fd)
                raise
            with fh:
                fh.write(data)
            os.replace(tmp, self._path(key))
        except BaseException:
            try:
                os.unlink(tmp)
            except OSError:
                pass
            raise


def source_digest(*functions) -> str:
    """sha256 of the functions' source, in order; where no source is available (an install without it), the
    package's own version stands in."""
    try:
        text = "\x00".join(inspect.getsource(f) for f in functions)
    except (OSError, TypeError):
        return "version " + str(getattr(importlib.import_module(__package__), "__version__"))
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def cert_inputs(expr: sp.Expr, syms, lift_max: int, digest: str) -> dict:
    """Every input that decides polya_certify's answer, as plain data (the entry records it; the key hashes it)."""
    from . import STAMP_VERSION

    return {"format": CACHE_FORMAT, "stamp": STAMP_VERSION, "sympy": sp.__version__, "source_digest": digest,
            "lift_max": int(lift_max), "syms": [sp.srepr(s) for s in syms], "expr": sp.srepr(expr)}


def cert_key(inputs: dict) -> str:
    """The key of a call's inputs (cert_inputs): sha256 of their canonical JSON."""
    payload = json.dumps(inputs, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:32]


def encode_poly(e: sp.Expr, syms) -> list | None:
    """`e` as exact data over `syms`: [[exponents...], "p" or "p/q"] per term; None if it is not a polynomial with
    rational coefficients in `syms` (then it is not stored)."""
    try:
        p = sp.Poly(e, *syms) if syms else None
        terms = p.terms() if p is not None else [((), e)]
        out = []
        for monom, c in terms:
            q = sp.Rational(c)
            if q != c:
                return None
            out.append([[int(k) for k in monom], f"{q.p}" if q.q == 1 else f"{q.p}/{q.q}"])
        return out
    except (sp.PolynomialError, TypeError, ValueError):
        return None


def decode_poly(data, syms, max_degree: int | None = None) -> sp.Expr | None:
    """encode_poly's inverse over `syms`, with no parser: None for anything malformed, for a coefficient int() cannot
    read (more digits than the interpreter allows), and for a term whose total degree exceeds `max_degree`."""
    if not isinstance(data, list):
        return None
    terms = []
    for item in data:
        if not (isinstance(item, list) and len(item) == 2):
            return None
        monom, coeff = item
        if not (isinstance(monom, list) and len(monom) == len(syms)
                and all(isinstance(k, int) and not isinstance(k, bool) and k >= 0 for k in monom)):
            return None
        if max_degree is not None and sum(monom) > max_degree:
            return None
        if not (isinstance(coeff, str) and _COEFF.fullmatch(coeff)):
            return None
        num, _, den = coeff.partition("/")
        try:
            p, q = int(num), int(den) if den else 1
        except ValueError:
            return None
        if q == 0:
            return None
        c = sp.Rational(p, q)
        terms.append(c * sp.Mul(*[s ** k for s, k in zip(syms, monom)]))
    return sp.Add(*terms)


def memoize(cache: DiskCache, key_fn):
    """Decorator for expensive family internals (comparator searches, closed
    forms): results must be JSON-able.  Family authors opt in explicitly —
    the tool never caches user code behind their back.

    Its limits, stated (R1C, the certification-cache item): the key is
    repr(key_fn(*args)) and nothing else. Keyword arguments are not passed
    through and are not part of the key. repr of a sympy Symbol prints its name
    only, so two symbols that differ only in their assumptions share a key. A
    stored value is returned as stored: nothing re-checks it."""

    def wrap(fn):
        def inner(*args):
            key = "user_" + hashlib.sha256(
                repr(key_fn(*args)).encode()
            ).hexdigest()[:32]
            got = cache.get(key)
            if got is not None:
                return got["value"]
            value = fn(*args)
            cache.put(key, {"value": value})
            return value

        return inner

    return wrap
