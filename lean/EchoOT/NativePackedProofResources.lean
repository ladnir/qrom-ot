module

public import EchoOT.HonestSimulationDecisionCodec
public import EchoOT.NativeProofComputational
public import EchoOT.NativeUniformResources
public import EchoOT.PackedPorts

/-! Canonical encoder for each observer submission in the packed protocol.
The setup and proof use the exact same representations as the native ports.
The observer's witness includes typed, ordinary packed-Regev coin matrices. -/

public section

namespace EchoOT.PackedPorts

open LocalUC PackedCodec PackedCodec.Format NativeProofAdmission
open HonestSimulation.Decision.Packed

variable (p : PackedInstance.Parameters)
  {Q V Proof PC SC Pad : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
  (B : PackedInstance.Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (proof : ∀ i, Format (Proof i))
attribute [local instance] PackedInstance.Parameters.prime

variable (i : ℕ) (A : p.Matrix i)

abbrev proofStatement : Format (ProofInterface.Statement (PackedInstance.primitives p B i A)) :=
  pair (branches (keyFormat p i)) (pair (branches (keyFormat p i))
    (branches (cipher (p.q i) (p.dim i) (p.challenge i) (p.packing i))))

abbrev proofWitness : Format (ProofInterface.Witness (PackedInstance.primitives p B i A)) :=
  pair (bits (p.challenge i))
    (branches (vector (p.rows i) (bits (PackedRegev.Columns (p.challenge i) (p.packing i)))))

/-- All proof games use the same public statement, witness, and proof
codecs. The ordinary resource polynomial is selected independently of
the setup matrix, QROM table and normalized advice. -/
def proofObservers (profile : NativeUniformResources.Profile) :
    ProofInterface.Admissible (p.Keys i) (Q i) (V i)
      (ProofInterface.Statement (PackedInstance.primitives p B i A))
      (ProofInterface.Witness (PackedInstance.primitives p B i A)) (Proof i)
      (D i).answerWidth (ProofInterface.relation (PackedInstance.primitives p B i A)) :=
  computational D i (proofStatement p B i A).enc (proofWitness p B i A).enc (proof i).enc
    (profile.input.eval i) (profile.at i) _

def adaptiveObservers (profile : NativeUniformResources.Profile) :
    AdaptiveProof.Admissible (p.Keys i) (Q i) (V i)
      (ProofInterface.Statement (PackedInstance.primitives p B i A))
      (ProofInterface.Witness (PackedInstance.primitives p B i A)) (Proof i)
      (D i).answerWidth (ProofInterface.relation (PackedInstance.primitives p B i A)) :=
  adaptiveComputational D i (proofStatement p B i A).enc (proofWitness p B i A).enc (proof i).enc
    (profile.input.eval i) (profile.at i) _

end EchoOT.PackedPorts

