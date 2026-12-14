import QromOT.Efficiency.Reduction.Codec.InitHonest
import QromOT.Efficiency.Sampling.SenderBody
import QromOT.Efficiency.Sampling.PassiveBody

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Probability Cslib.Crypto
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Receiver.Rows CertifiedNetworkCodecs HonestQPTState
open CertifiedFixed (PrefixSampler)
open scoped ENNReal NNReal

/-- Package a checked word sampler under an explicit negligible statistical bound. -/
def EncodedSampler.prefixSampler {X : ℕ → Type} {c : ∀ k, BitCode (X k)}
    {orig : ∀ k, ProbComp (X k)} (s : EncodedSampler c (fun k => (orig k).eval))
    (err : ℕ → NNReal) (negl : Negligible err) (bound : ∀ k, s.error k ≤ (err k : ENNReal)) :
    PrefixSampler c orig where
  sample := s.draw
  ppt := s.ppt
  err := err
  negl := negl
  close k := (s.close k).mono (bound k)

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}
  (I : CertifiedProfile.Instances F)
  [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]

noncomputable def senderPrefixSampler
    (s : EncodedSampler (fun k => senderPrefix (F k) (T k) (D k))
      (fun k => (CertifiedProfile.senderInitial I k).eval))
    (err : ℕ → NNReal) (negl : Negligible err) (bound : ∀ k, s.error k ≤ (err k : ENNReal)) :
    PrefixSampler (fun k => senderPrefix (F k) (T k) (D k)) (CertifiedProfile.senderInitial I) :=
  s.prefixSampler err negl bound

variable [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]

noncomputable def passivePrefixSampler
    {tail : ∀ k, BitCode (I.hide k).Tail} {matrix : ∀ k, BitCode (F k).RowPub}
    (w : HonestQPTFrame.FieldWidths F D T) (v : HonestQPTFrame.FieldValidity F D T)
    (ht : UniformCode tail) (hm : UniformCode matrix)
    (s : EncodedSampler (fun k => honestCoins (F k) (T k) (D k) (tail k))
      (fun k => (QromOT.BatchOTq.Compact.PassiveReduction.coins (I.enc k) (I.key k) (I.hide k)).eval))
    (err : ℕ → NNReal) (negl : Negligible err) (bound : ∀ k, s.error k ≤ (err k : ENNReal)) :
    PrefixSampler (fun k => honestPrefix (F k) (T k) (D k) (tail k) (matrix k))
      (CertifiedProfile.passiveInitial I) :=
  ((honestInitializer w v ht hm s).withLaw fun k => (ProbComp.eval_map honestStart (QromOT.BatchOTq.Compact.PassiveReduction.coins (I.enc k) (I.key k) (I.hide k))).symm).prefixSampler err negl bound

end QromOT.BatchOT.Global.CertifiedFixedCodec
