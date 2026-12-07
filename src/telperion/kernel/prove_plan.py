"""The `prove --kernel` composite plan and `attributed` (K-2 K2-6, K2_SHEET v0.3 section 2.5, section 7, T-7).

ONE composite replay of [TpK_<rand>_Stmt, TpK_<rand>_Cert, TpK_<rand>_Tie] runs three sections, in order:
- AUDIT with targets ("TpK_<rand>.main",) only: main's own axioms, and main's non-library closure for `attributed`;
- TIE (kernel/sections.TieSection): main is a theorem of the Tie module whose type is the constant stmt;
- FP in value mode, target TpK_<rand>.stmt: the fingerprint of the statement that was checked.
No PROBE in K-2.

`attributed` is read exactly from the AUDIT result: the emitter's theorem is among the constants the audit lists for
the module TpK_<rand>_Cert in main's closure (`AuditResult.nonlib_modules`, the callback's `nonlib_const` lines). It
is False when the tie tactic closed the statement without the certificate: still KERNEL_CHECKED, but a finding."""
from __future__ import annotations

from ..checks.audit import AuditResult, AuditSpec
from ..checks.negation_probe import ProbeSpec
from .sections import AuditSection, FingerprintSection, S3Section, TieSection
from .telescope import TeleSection


def prove_sections(rand: str, *, audit_nonce: str | None = None, fp_nonce: str | None = None,
                   vacuity: bool = False, cert_module: str | None = None) -> list:
    """[AUDIT on main, TIE, FP of stmt in value mode] for the modules TpK_<rand>_*; with `vacuity` (K3-5), then S3 and
    TELE on main (the Tie module's), with no witness (K-1 Q-1 d: a witnessed probe is a separate replay)."""
    ns = f"TpK_{rand}"
    tie = TieSection(rand)                                    # refuses a malformed rand first
    audit = AuditSection(AuditSpec(imports=(f"{ns}_Stmt", cert_module or f"{ns}_Cert", f"{ns}_Tie"),   # K4-3
                                   targets=(f"{ns}.main",)),
                         nonce=audit_nonce)
    plan = [audit, tie, FingerprintSection([f"{ns}.stmt"], mode="value", nonce=fp_nonce)]
    if vacuity:
        spec = ProbeSpec(f"{ns}_Tie", f"{ns}.main")
        plan += [S3Section(spec), TeleSection(spec)]
    return plan


def attributed(audit: AuditResult, rand: str, cert_theorem: str, cert_module: str | None = None) -> bool:
    """Whether the emitter's theorem `cert_theorem` is in main's closure, from the Cert module's constants."""
    if not isinstance(audit, AuditResult):
        raise ValueError(f"attributed needs the AUDIT section's AuditResult, not {audit!r}")
    return cert_theorem in audit.nonlib_modules.get(cert_module or f"TpK_{rand}_Cert", [])   # K4-3: by the module
