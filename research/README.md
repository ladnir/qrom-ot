# Research artifacts

[echo](echo) preserves the single-transfer proof. Its
[simulation bound](echo/EchoOT/InteractivePacked.lean) assumes the properties
of the common-plaintext argument. It uses a separate experiment, Lean
4.36.0-rc2 and CSLib Frontier at `7aaac2bcf2a2e3dd36726ce691d9975d2412ba71`.

Run `bash tools/check-lean.sh echo` from the repository root to build and
check the echo result. The [main proof](../lean) has no dependency on this
project. Earlier development snapshots are available through Git history.
