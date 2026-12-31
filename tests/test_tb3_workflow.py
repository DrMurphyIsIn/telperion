"""Track B, B-3 (B3_SHEET v0.4 with addenda 1 and 2; RED v0.3 W-1 to W-18): the sandbox-controls workflow, by text.

The workflow runs hostile plants on a fresh Linux runner, so it is built as if a plant could escape (s-3, v-1, v-3,
y-7): no trigger that carries secrets, a read-only token kept by nothing, every fetch pinned, and a time bound. Each
row reads the file's text; the readers are plain line reads, with no YAML library. The two controls run the readers on
planted text. No Lean and no network.
"""
from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = ROOT / ".github" / "workflows" / "sandbox-controls.yml"
CHECKOUT_SHA = "11d5960a326750d5838078e36cf38b85af677262"            # actions/checkout, tag v4 (B3_fetch f1)
SETUP_PYTHON_SHA = "a26af69be951a213d495a4c3e4e4022e16d87065"        # actions/setup-python, tag v5 (B3_fetch f2)
ELAN_URL = ("https://github.com/leanprover/elan/releases/download/v4.5.0/"
            "elan-x86_64-unknown-linux-gnu.tar.gz")                     # B3_fetch f3
ELAN_SHA256 = "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4"   # B3_fetch f4
BWRAP_PIN = "bubblewrap=0.9.0-1ubuntu0.3"                              # B3_fetch f7 (bb d1e1e262)


def _text() -> str:
    return WORKFLOW.read_text(encoding="utf-8")


def _block(text: str, key: str) -> list[str]:
    """The lines indented under a top-level `key:`."""
    lines = text.splitlines()
    out, inside = [], False
    for ln in lines:
        if re.match(rf"^{re.escape(key)}:\s*$", ln):
            inside = True
            continue
        if inside:
            if ln and not ln.startswith((" ", "#")):
                break
            out.append(ln)
    return out


def trigger_keys(text: str) -> set[str]:
    return {m.group(1) for ln in _block(text, "on") if (m := re.match(r"^  ([a-z_]+):", ln))}


def run_steps(text: str) -> list[str]:
    """The text of every `run:` step (the inline form and the block form)."""
    out, cur, ind = [], None, None
    for ln in text.splitlines():
        m = re.match(r"^(\s*)(?:- )?run:\s*(\|)?\s*(.*)$", ln)
        if m:
            if cur is not None:
                out.append("\n".join(cur))
            cur, ind = [m.group(3)] if m.group(3) else [], len(m.group(1))
            continue
        if cur is not None:
            if ln.strip() and len(ln) - len(ln.lstrip()) <= ind:
                out.append("\n".join(cur))
                cur = None
            else:
                cur.append(ln.strip())
    if cur is not None:
        out.append("\n".join(cur))
    return out


def secrets_refs(text: str) -> int:
    return text.count("secrets.")


# ---------------------------------------------------------------- v-1
def test_W1_triggers_are_push_and_pull_request_only():
    assert trigger_keys(_text()) == {"push", "pull_request"}


def test_W2_no_trigger_that_carries_secrets():
    t = _text()
    assert not re.search(r"\b(pull_request_target|workflow_run|schedule)\b", t)


def test_W3_permissions_contents_read_top_and_job():
    t = _text()
    assert [ln.strip() for ln in _block(t, "permissions") if ln.strip()] == ["contents: read"]
    job_perms = re.findall(r"^    permissions:\n((?:      .*\n)+)", t, re.M)
    assert [[x.strip() for x in b.splitlines()] for b in job_perms] == [["contents: read"]]


def test_W4_no_id_token():
    assert "id-token" not in _text()


def test_W5_checkout_keeps_no_credential():
    t = _text()
    assert re.search(r"actions/checkout@[0-9a-f]{40}[^\n]*\n(?:\s+#.*\n)*\s+with:\n\s+persist-credentials: false", t)


def test_W6_no_secrets_reference():
    assert secrets_refs(_text()) == 0


# ---------------------------------------------------------------- y-7
def test_W7_no_event_or_head_ref_expression_in_a_run_step():
    for body in run_steps(_text()):
        assert "${{ github.event." not in body and "${{ github.head_ref" not in body, body


def test_W8_runs_on_ubuntu_24_04():
    assert re.findall(r"^\s+runs-on:\s*(\S+)", _text(), re.M) == ["ubuntu-24.04"]


# ---------------------------------------------------------------- v-3, z-2, addenda 1 and 2
def test_W9_every_action_is_pinned_by_its_sha():
    uses = re.findall(r"uses:\s*(\S+)", _text())
    assert uses == [f"actions/checkout@{CHECKOUT_SHA}", f"actions/setup-python@{SETUP_PYTHON_SHA}"], uses


def test_W10_bubblewrap_by_its_pinned_version():
    assert any(f"apt-get install -y {BWRAP_PIN}" in b for b in run_steps(_text()))


def test_W11_elan_tarball_by_url_and_sha256():
    t = _text()
    assert ELAN_URL in t and ELAN_SHA256 in t


def test_W12_sha256_checked_before_the_unpack():
    joined = "\n".join(run_steps(_text()))
    i, j = joined.find("sha256sum -c"), joined.find("tar ")
    assert 0 <= i < j, (i, j)


def test_W13_no_installer_script():
    """c-4: no installer script; the tarball's elan-init binary runs only after `sha256sum -c`, with its flags."""
    t = _text()
    assert "elan-init.sh" not in t
    joined = "\n".join(run_steps(t))
    i = joined.find("sha256sum -c")
    j = joined.find("./elan-init -y --no-modify-path --default-toolchain none")
    assert 0 <= i < j, (i, j)


def test_W14_bwrap_version_is_printed():
    assert any("bwrap --version" in b for b in run_steps(_text()))


def test_W15_controls_required_on_the_pytest_step():
    assert re.search(r"TB3_CONTROLS_REQUIRED:\s*['\"]?1['\"]?", _text())


def test_W16_one_purpose_the_controls_only():
    pytest_runs = [b for b in run_steps(_text()) if "pytest" in b]
    want = ["python", "-m", "pytest", "tests/test_tb3_controls.py", "-rA"]
    assert len(pytest_runs) == 1 and pytest_runs[0].split() == want, pytest_runs


def test_W17_apt_cache_policy_beside_bwrap_version():
    step = next(b for b in run_steps(_text()) if "bwrap --version" in b)
    assert BWRAP_PIN in step and "apt-cache policy bubblewrap" in step
    assert step.index(BWRAP_PIN) < step.index("apt-cache policy bubblewrap")


def test_W18_timeouts_on_the_job_and_the_pytest_step():
    vals = [int(v) for v in re.findall(r"^\s+timeout-minutes:\s*(\d+)", _text(), re.M)]
    assert len(vals) == 2 and vals[0] <= 45 and vals[1] <= 30, vals


# ---------------------------------------------------------------- the readers' controls, on planted text
def test_control_a_secret_carrying_trigger_is_read():
    planted = "on:\n  push:\n  pull_request_target:\njobs: {}\n"
    assert trigger_keys(planted) == {"push", "pull_request_target"}


def test_control_a_secrets_reference_is_counted():
    planted = "jobs:\n  j:\n    steps:\n      - run: echo ${{ secrets.x }}\n"
    assert secrets_refs(planted) == 1
    assert run_steps(planted) == ["echo ${{ secrets.x }}"]
