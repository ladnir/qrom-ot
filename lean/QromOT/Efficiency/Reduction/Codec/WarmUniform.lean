import QromOT.Efficiency.Reduction.Codec.WarmPPT
import QromOT.Efficiency.Reduction.Codec.UniformDraw

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOTq.Compact.PassiveReduction
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTField (Algebra)
open HonestQPTFrame
open Turing.MultiTapeTM ComputableInPolyTime

set_option backward.isDefEq.respectTransparency false in
private theorem pi_full {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) (n : ℕ) :
    Function.Surjective (c.pi n).enc := by
  intro w
  choose a ha using fun i => h (BitCode.block w i)
  refine ⟨a,?_⟩
  rw [BitCode.pi_enc]
  rw [show (fun i => c.enc (a i)) = BitCode.block w from funext ha,BitCode.unblock_block]

private theorem uniform_word_ppt {X : ℕ → Type} [∀ k, Fintype (X k)] [∀ k, Nonempty (X k)]
    {c : ∀ k, BitCode (X k)} (w : HasWidth c) (h : ∀ k, Function.Surjective (c k).enc) :
    IsPPTOn encUnary encBits (fun k => word (c k) <$> ProbComp.uniform (X k)) := by
  refine (sampleFull_ppt w h).congr fun k => ?_
  rw [ProbComp.eval_map,eval_sampleFull,ProbComp.eval_map,ProbComp.eval_uniform]

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, HonestQPTState.TapeFields (F k)}

theorem warmChoiceSampler_ppt (w : FieldWidths F D T) :
    IsPPTOn encUnary encBits (fun k => word (choice (F k)) <$> ProbComp.uniform (F k).Choice) :=
  uniform_word_ppt (choices_width w) (fun k =>
    pi_full zmod2Code (EncodedSampler.surjective_zmod_pow 1) (F k).n)

theorem warmPairSampler_ppt (w : FieldWidths F D T)
    (hm : ∀ k, Function.Surjective (D k).message.enc) :
    IsPPTOn encUnary encBits (fun k => word (pairs (F k) (D k)) <$> ProbComp.uniform (F k).Pairs) :=
  uniform_word_ppt (width_pi (width_pi w.message (const 2)) w.n) (fun k =>
    pi_full ((D k).message.pi 2) (pi_full (D k).message (hm k) 2) (F k).n)

end QromOT.BatchOT.Global.CertifiedFixedCodec
