import QromOT.Efficiency.Reduction.Codec.PrefixSampler
import QromOT.Efficiency.Reduction.Codec.SenderPPT
import QromOT.Efficiency.Reduction.Codec.Tapes

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Probability Cslib.Crypto
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Receiver.Rows CertifiedNetworkCodecs HonestQPTState
open CertifiedFixed (PrefixSampler)
open scoped ENNReal NNReal

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}
  (I : CertifiedProfile.Instances F)
  [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]

noncomputable def senderFromFields
    (w : HonestQPTFrame.FieldWidths F D T)
    (fields : SenderFields (T := T) (D := D) I.key)
    (err : ℕ → NNReal) (negl : Negligible err)
    (bound : ∀ k, (senderCoinsDraw w fields).error k ≤ (err k : ENNReal)) :
    PrefixSampler (fun k => senderPrefix (F k) (T k) (D k)) (CertifiedProfile.senderInitial I) :=
  senderPrefixSampler I
    ((senderInitializer w (senderCoinsDraw w fields)).withLaw fun k =>
      (ProbComp.eval_map senderStart (QromOT.BatchOT.FS.KeyMemory.Coins.sample (I.key k))).symm)
    err negl bound

variable [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]

noncomputable def passiveFromFields
    {tail : ∀ k, BitCode (I.hide k).Tail} {matrix : ∀ k, BitCode (F k).RowPub}
    (w : HonestQPTFrame.FieldWidths F D T) (v : HonestQPTFrame.FieldValidity F D T)
    (ht : UniformCode tail) (hm : UniformCode matrix)
    (fields : HonestFields (T := T) (D := D) (tail := tail) I.enc I.key)
    (err : ℕ → NNReal) (negl : Negligible err)
    (bound : ∀ k, (honestCoinsDraw w fields).error k ≤ (err k : ENNReal)) :
    PrefixSampler (fun k => honestPrefix (F k) (T k) (D k) (tail k) (matrix k))
      (CertifiedProfile.passiveInitial I) :=
  passivePrefixSampler I w v ht hm (honestCoinsDraw w fields) err negl bound

end QromOT.BatchOT.Global.CertifiedFixedCodec
