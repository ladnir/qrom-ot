import Batteries.Tactic.OpenPrivate
import QromOT.Efficiency.Reduction.Codec.WarmUniform
import QromOT.Efficiency.Simulator.State

namespace QromOT.BatchOT.Global.SimQPTExplicit
open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkPorts CertifiedNetworkCodecs HonestQPTState CertifiedFixedCodec
open HonestQPTFrame (FieldWidths)
open CertifiedPartyUniform Turing.MultiTapeTM ComputableInPolyTime
open private uniform_word_ppt pi_full from QromOT.Efficiency.Reduction.Codec.WarmUniform

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem senderRawBits_ppt (w : FieldWidths F D T) :
    IsPPTOn encUnary encBits (fun k => word (rows (F k) zmod2Code) <$> ProbComp.uniform ((F k).Row → ZMod 2)) := by
  refine uniform_word_ppt (width_pi (const 1) w.rows) (fun k output => ?_)
  obtain ⟨x,hx⟩ := pi_full zmod2Code (EncodedSampler.surjective_zmod_pow 1) (Fintype.card (F k).Row) output
  let e := Equiv.arrowCongr (F k).rowEnum (Equiv.refl (ZMod 2))
  refine ⟨e.symm x,?_⟩
  change ((zmod2Code.pi (Fintype.card (F k).Row)).transfer e).enc (e.symm x) = output
  rw [BitCode.transfer_enc,e.apply_symm_apply,hx]

theorem senderOutSeed_ppt [∀ k, Nonempty (F k).OutSeed] (w : FieldWidths F D T)
    (h : ∀ k, Function.Surjective (D k).outSeed.enc) :
    IsPPTOn encUnary encBits (fun k => word (D k).outSeed <$> ProbComp.uniform (F k).OutSeed) :=
  uniform_word_ppt w.outSeed h

end QromOT.BatchOT.Global.SimQPTExplicit
