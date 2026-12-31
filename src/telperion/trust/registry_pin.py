"""The hypothesis registry's pin (R2-1a a-2; arch R2_1A_A2_NOTE v0.4 2.1, bb's N-2 and r-1, and bb's Q-1 on a-2's RED).

trust/registry.load_registry refuses a registry whose digest is not this constant. It is a trust file of its own, so it
is not among the inputs of the policy digest: a signature moves this pin, never a result's policy digest. The digest
covers every byte of every file under src/telperion/hypotheses/, so the pin moves on EVERY change there (an entry, an
env pair, a signature, a check record), in the same reviewed diff. A test computes the digest from the tree and holds
it equal to this pin.

On main the registry holds no file (bb r-1: the entries stay on their branch until the user's word on publication),
so the pin is the digest of no file: the sha256 of the canonical JSON "[]"."""

REGISTRY_PIN = "4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945"
