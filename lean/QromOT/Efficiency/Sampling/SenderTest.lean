import QromOT.Efficiency.Sampling.SenderFields
import QromOT.Efficiency.Reduction.Codec.SenderDefault

/-! # Corrupt-sender test with a single read-only LWE challenge

The sampler is charged at initialization. Public queries Q, submitted
entries W and internal activations N determine separate degree bounds.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace QromOT.BatchOT.Global.CertifiedProfile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts CertifiedNetworkBounds
open QromOT.BatchOT.CertifiedHash
open CertifiedSender (KeyReplyPort Implementation)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]

variable (I : Instances F) (D : ∀ k, CertifiedNetworkCodecs.Fields (F k))
    (sid : Sid) {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
    (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
    (A : Computational.Global.Adversary (CertifiedSetupWords.deployment F sid)
      (boundary (LA := LA) F D external) (realNetwork F))

open CertifiedFixed
open Cslib.Probability.PMF (uniformOfFintype)
variable {coords : ∀ k, Codecs (F k)} {s : ℕ} {sidCode : Sid ↪ BitString s}
  {port : KeyReplyPort F}
  {circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => sidCode) coords (fun _ => sid)}

open CertifiedRows HonestQPTFrame CertifiedFixedCodec CertifiedPartyUniform
variable {matrix : ∀ k, BitCode (F k).RowPub}
  {T : ∀ k, HonestQPTState.TapeFields (F k)} [∀ k, Nonempty (F k).Row]
open HonestQPTField (Algebra Crypto)
open HonestQPTTags (CheckIndex)
open HonestQPTFirst (LocalWidths)
open scoped ENNReal NNReal

theorem sender_implementation_fields
    (budget : GateBudget circuit) (dims : Widths F sidCode coords)
    (bounds : CertifiedNetworkWidths.PrimitiveBounds F D)
    (u : PublicWords sidCode coords sid)
    (w : WriteFields F D) (t : FieldWidths F D T) (v : FieldValidity F D T)
    (a : ChallengeCode matrix port) (g : Crypto F D T)
    (alg : Algebra F D) (idx : CheckIndex F D) (wa : LocalWidths F)
    (nw : ComputableInPolyTime (fun k => (F k).w) encUnary encUnary)
    (key : DefaultWord (fun k => (F k).keyCode)) (pad : DefaultWord (fun k => (F k).padCode))
    (keygen : DefaultWord (fun k => (T k).keygen))
    (seed : DefaultWord (fun k => (F k).seedCode)) (outSeed : DefaultWord (fun k => (D k).outSeed))
    (fields : SenderFields (T := T) (D := D) I.key)
    (err : ℕ → NNReal) (negl : Negligible err)
    (bound : ∀ k, (senderCoinsDraw t fields).error k ≤ (err k : ENNReal))
    (Z : Computational.Global.Tester (CertifiedSetupWords.deployment F sid)
      (boundary (LA := LA) F D external) {0}) (z : ℕ → List Bool) (Q W N : ℕ → ℕ)
    (caller : Caller D sid (LA := LA) external A {0} Z z Q W N) :
    Nonempty (Implementation port (senderTest I D sid (LA := LA) external A coords sidCode Z
      (Q + W) N) z) := by
  let d := senderDefault t key pad keygen seed outSeed
  refine sender_implementation I D sid (LA := LA) external A budget dims bounds a.norm ?_ Z z Q W N caller
  exact senderController_fields I D sid d.val u w t v a g alg idx wa nw d.ppt fields err negl bound

end QromOT.BatchOT.Global.CertifiedProfile
