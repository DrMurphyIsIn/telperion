"""Door B on one composite replay: `KernelPipeline.check_built` and `CheckVerdict` (K-1 K1-5, sheet v0.3 §3, Q-3,
Q-10, Q-11, S-4; KERNEL_BRIDGE_ARCH v0.3 L2/L3). Nothing calls it yet (that is K-5); K-1 only shows, in the Lean
block, that it equals the three-replay path.

`check_built(module, theorems, ...)` runs:
- ONE composite replay of `module` (sheet Q-3's single rule): target `[module]`, trusted imports `["Mathlib"]`,
  `callback_takes_closure=True`, `allow_sorry` as given (default True, as missions' three runs today), a fresh
  DEFAULT_HEARTBEATS budget per section, one memory bound, one timeout (default 3600). Its sections are AUDIT (all
  theorems), FP (type mode, all theorems), and a PROBE for each theorem without a witness;
- one SEPARATE replay per theorem WITH a witness (Q-1 d), with today's probe callback, whose ReplayResult is kept so
  that its olean_sha256, olean_closure and trusted_env_sha256 can be compared with the composite's (S-4).
It takes no exceptions-file selector of any kind (Q-11): pinned_env runs with its defaults, so a below-floor env is
refused and every theorem is ERROR(INFRA). It prints nothing and adds no trust.claims status (Q-10).

Per theorem, the first matching row (Q-10, S-4):
| # | condition | verdict | passing |
|---|---|---|---|
| 1 | the replay could not be set up (env, manifest, pinned toolchain) | ERROR(INFRA) | no |
| 2 | the composite is PROTOCOL, or the AUDIT or FP section (they cover every theorem) or the theorem's probe section RAISED or held a foreign line | ERROR | no |
| 3 | the replay FAILED (a refusal) | REFUSED(<its text>) | no |
| 3b | the replay ended in any other ERROR | ERROR | no |
| 4 | missing from the audit's targets (or kind "missing"), or the audit verdict is not PASS | AUDIT_FAIL | no |
| 5 | its axioms are not a subset of the module list | ERROR(axioms) | no |
| 6 | its axioms include a refused or non-clean axiom | AXIOMS_UNCLEAN | no |
| 7 | no fingerprint for it | ERROR(fingerprint) | no |
| 8 | probe VACUOUS / REFUTED | VACUOUS / REFUTED | no |
| 9 | probe UNEXAMINED | UNEXAMINED | no |
| 10 | probe PROBE_ONLY | PROBE_ONLY | no |
| 11 | a WITNESSED separate run whose olean_sha256, olean_closure or trusted_env_sha256 differs from the composite's | ERROR(binding) | no |
| 12 | probe WITNESSED from a separate run bound to the composite: all three digests PRESENT (not None, closure not empty) on both sides and equal | WITNESSED | yes |
| 13 | anything not matched above | ERROR | no |
`passing` is data for K-5 (the same terms as missions.provenance.checks_problem for a WITNESSED probe).
An empty theorem list, or a theorem named twice, is refused with ValueError before any replay runs (bb P-4)."""
from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path

from ..checks import lean_replay, negation_probe
from ..checks.audit import AuditResult, AuditSpec
from ..checks.fingerprint import Fingerprints
from ..checks.negation_probe import ProbeResult, ProbeSpec, TACTIC_IMPORTS
from ..trust.policy import DEFAULT_HEARTBEATS, DEFAULT_MEMORY_MB, classify_axioms
from .composite import render_composite, section_results, split_sections, plan_of
from .sections import AuditSection, FingerprintSection, ProbeSection

_SETUP = "cannot set up the replay"


@dataclass(frozen=True)
class TheoremVerdict:
    theorem: str
    verdict: str
    passing: bool
    detail: str = ""


@dataclass
class CheckVerdict:
    module: str
    theorems: dict[str, TheoremVerdict]
    replay_status: str
    replay_detail: str
    axioms: list[str] | None
    olean_sha256: str | None
    olean_closure: list
    trusted_env_sha256: str | None
    audit: object = None                              # the AUDIT section's AuditResult (or ValueError)
    fingerprints: object = None                       # the FP section's Fingerprints (or ValueError)
    probes: dict[str, object] = field(default_factory=dict)   # theorem -> ProbeResult (composite or witnessed run)


def _same_binding(a, b) -> bool:
    """All three digests present on both sides (bb P-2) and equal."""
    present = all(x.olean_sha256 and x.olean_closure and x.trusted_env_sha256 for x in (a, b))
    return present and (a.olean_sha256, a.olean_closure, a.trusted_env_sha256) == \
        (b.olean_sha256, b.olean_closure, b.trusted_env_sha256)


class KernelPipeline:
    @staticmethod
    def check_built(module: str, theorems: list[str], *, project: Path | None = None, untrusted_paths=(),
                    trusted_env=None, manifest=None, elan_home=None, wrapper: list[str] | None = None,
                    timeout: int = 3600, memory_mb: int | None = DEFAULT_MEMORY_MB, allow_sorry: bool = True,
                    witnesses: dict[str, str] | None = None) -> CheckVerdict:
        """See the module docstring."""
        if not theorems:
            raise ValueError("check_built needs at least one theorem")
        repeated = sorted({t for t in theorems if list(theorems).count(t) > 1})
        if repeated:
            raise ValueError(f"check_built: repeated theorem(s) {repeated}")
        witnesses = dict(witnesses or {})
        plain = [t for t in theorems if t not in witnesses]
        sections = [AuditSection(AuditSpec(imports=(module,), targets=tuple(theorems))),
                    FingerprintSection(list(theorems)),
                    *[ProbeSection(ProbeSpec(module, t)) for t in plain]]
        common = dict(project=project, untrusted_paths=untrusted_paths, trusted_env=trusted_env, manifest=manifest,
                      elan_home=elan_home, wrapper=wrapper, timeout=timeout, memory_mb=memory_mb,
                      allow_sorry=allow_sorry)
        r = lean_replay.run_replay([module], render_composite(sections), trusted_imports=["Mathlib"],
                                   heartbeats=DEFAULT_HEARTBEATS * len(sections), callback_takes_closure=True,
                                   **common)
        results = section_results(sections, r)
        audit, fps = results[0], results[1]
        probes: dict[str, object] = {t: res for t, res in zip(plain, results[2:])}
        witnessed_runs = {}
        for t, w in witnesses.items():
            spec = ProbeSpec(module, t, w, TACTIC_IMPORTS)
            wr = lean_replay.run_replay(spec.module, negation_probe.render_callback(t, w),
                                        trusted_imports=spec.imports, **common)
            witnessed_runs[t] = wr
            probes[t] = negation_probe.classify_replay(wr, spec)
        protocol = None
        if r.status == "OK":
            _, protocol = split_sections(r.output, r.tag, plan_of(sections), sections)
        verdicts = {t: _verdict(t, r, protocol, audit, fps, probes.get(t), witnessed_runs.get(t), sections, plain)
                    for t in theorems}
        return CheckVerdict(module, verdicts, r.status, r.detail, r.axioms, r.olean_sha256, list(r.olean_closure),
                            r.trusted_env_sha256, audit, fps, probes)


def _section_error(sections, plain, t, r) -> str | None:
    """Why a section covering theorem `t` is ERROR (RAISED or a foreign line), or None: the AUDIT and FP sections
    (they cover every theorem, bb P-1) and, for a witness-free theorem, its PROBE section."""
    if r.status != "OK":
        return None
    slices, why = split_sections(r.output, r.tag, plan_of(sections), sections)
    if slices is None:
        return None
    covering = [(0, "AUDIT"), (1, "FP")] + ([(2 + plain.index(t), "PROBE")] if t in plain else [])
    for i, name in covering:
        sl = slices[i]
        if sl.raised is not None:
            return f"{name} section RAISED: {sl.raised}"
        if sl.foreign is not None:
            return f"{name} section holds a foreign protocol line: {sl.foreign}"
    return None


def _verdict(t: str, r, protocol, audit, fps, probe, witnessed, sections, plain) -> TheoremVerdict:
    def v(verdict, detail="", passing=False):
        return TheoremVerdict(t, verdict, passing, detail)

    if r.status == "ERROR" and r.detail.startswith(_SETUP):                                  # 1
        return v("ERROR(INFRA)", r.detail)
    if protocol is not None:                                                                 # 2
        return v("ERROR", f"composite PROTOCOL: {protocol}")
    pe = _section_error(sections, plain, t, r)
    if pe is not None:
        return v("ERROR", pe)
    if r.status == "FAILED":                                                                 # 3
        return v(f"REFUSED({r.detail})", r.detail)
    if r.status != "OK":                                                                     # 3b
        return v("ERROR", f"replay {r.status}: {r.detail}")
    if not isinstance(audit, AuditResult):                                                   # 4
        return v("ERROR", f"audit section: {audit}")
    target = next((x for x in audit.targets if x.name == t), None)
    if target is None or target.kind == "missing" or audit.verdict != "PASS":
        return v("AUDIT_FAIL", f"audit {audit.verdict or 'no verdict'}: {'; '.join(audit.failures)[:500]}")
    if not set(target.axioms) <= set(r.axioms or []):                                        # 5
        return v("ERROR(axioms)", f"{t}'s axioms {sorted(target.axioms)} are not in the module's {r.axioms}")
    _clean, refused, other = classify_axioms(target.axioms)                                  # 6
    if refused or other:
        return v("AXIOMS_UNCLEAN", f"refused {list(refused)}, not clean {list(other)}")
    if not isinstance(fps, Fingerprints) or t not in fps:                                    # 7
        return v("ERROR(fingerprint)", str(fps)[:500] if not isinstance(fps, Fingerprints) else "not printed")
    if not isinstance(probe, ProbeResult):
        return v("ERROR", f"probe: {probe}")
    if probe.verdict in ("VACUOUS", "REFUTED"):                                              # 8
        return v(probe.verdict, probe.detail)
    if probe.verdict == "UNEXAMINED":                                                        # 9
        return v("UNEXAMINED", probe.detail)
    if probe.verdict == "PROBE_ONLY":                                                        # 10
        return v("PROBE_ONLY", probe.detail)
    if probe.verdict == "WITNESSED" and witnessed is not None:
        if not _same_binding(witnessed, r):                                                  # 11
            return v("ERROR(binding)", "the witnessed run's olean_sha256, olean_closure or trusted_env_sha256 "
                                       "differs from the composite's")
        return v("WITNESSED", probe.detail, passing=True)                                    # 12
    return v("ERROR", f"unmatched: probe {probe.verdict}")                                   # 13
