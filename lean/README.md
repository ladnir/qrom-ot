# Lean proof guide

The public entry point is [QromOT.lean](QromOT.lean).

```lean
import QromOT

#check @QromOT.regev_realizes_ot
#print axioms QromOT.regev_realizes_ot
```

For security parameter `k`, the theorem covers `k + 1` chosen transfers of
`k + 1` bits. Its cryptographic hypothesis is Gaussian decision LWE against
quantum algorithms with independent quantum advice. It gives an honest-party
QPT certificate and CSLib's `Computational.Global.EmulatesOn` for the real
batch protocol and the wrapped ideal OT. The wrapper forwards programming
requests with the ideal functionality's authenticated session identity.

## Reading the proof

| Question | Start here |
| --- | --- |
| What is the exact statement? | [Theorem](QromOT/Theorem.lean) fixes the control interface. [GlobalSecurity](QromOT/Regev/GlobalSecurity.lean) proves `gaussian_global_ot` for general control interfaces with polynomial reply bounds. |
| Which messages are exchanged? | [Params](QromOT/Protocol/Params.lean) and [FiatShamir](QromOT/Protocol/FiatShamir.lean) give the types and check equations. [FiatShamirProtocol](QromOT/Protocol/FiatShamirProtocol.lean) gives the single-session machines. |
| How is global access enforced? | [Layout](QromOT/Global/Authenticated/Layout.lean), [Forward](QromOT/Global/Authenticated/Forward.lean) and [OT](QromOT/Global/Authenticated/OT.lean) connect the machines to the shared oracle and the authenticated ideal wrapper. |
| Where do the security bounds come from? | [Security](QromOT/Security) contains the hybrids, including the receiver freshness proof and the adaptive Fiat–Shamir analysis. [Algebra](QromOT/Algebra) contains their algebraic ingredients. |
| Where are the costs proved? | [Efficiency](QromOT/Efficiency) builds the honest execution, simulator and tests. [GlobalOT](QromOT/Efficiency/Execution/GlobalOT.lean) assembles the computational emulation. Query counts and polynomial running time have separate proofs. |
| How is the family instantiated? | [Gaussian](QromOT/Regev/Gaussian.lean), [sampling](QromOT/Regev/Sampling/Assembly.lean) and [negligibility](QromOT/Regev/Bounds/Negligibility.lean) relate finite-tape execution to the Gaussian assumption. |

## Building

Use the toolchain selected by `lean-toolchain`. From this directory, run
`lake exe cache get` to fetch available dependency artifacts and `lake build`
to build the main result. The manifest pins all sources. No sibling
checkout or path override is required.

For the full check, run

```sh
lake build Checks
lake env lean -DwarningAsError=true Verify.lean
```

[Checks](Checks.lean) imports the public theorem, the two fixed-profile
reductions and auxiliary lemmas outside those dependency trees.
[Verify](Verify.lean) audits every imported OT and CSLib Frontier declaration,
including generated and private declarations. It rejects axioms other than
`propext`, `Classical.choice` and `Quot.sound`, checks the public signature
at a word-valued session identifier and prints selected axiom reports.

## Fixed profiles

`lake build QromOT.Concrete` builds the four-round module-LWE reductions
for the reference and compact 128-transfer profiles. Their statements are in
[FSRealization](QromOT/Concrete/FSRealization.lean). These reductions use
the session-local experiment and count calls. They share supporting lemmas
with the growing family. The global theorem uses the Regev family.
Neither verification certifies the C++ implementation or assigns a concrete
security level to its benchmark profiles.
