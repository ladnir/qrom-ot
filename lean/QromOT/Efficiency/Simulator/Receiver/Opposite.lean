import QromOT.Efficiency.Reduction.Codec.UniformDraw
import QromOT.Efficiency.Simulator.WordStage

/-! # The receiver's opposite-tag vector uses an exact strict-PPT bit draw -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum QromOT QromOT.BatchOTq Compact
open CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedPartyUniform CertifiedFixedCodec
open Turing.MultiTapeTM ComputableInPolyTime

private theorem pi_word_surjective {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) (n : ℕ) :
    Function.Surjective (c.pi n).enc := by
  intro w
  choose a ha using fun i => h (BitCode.block w i)
  refine ⟨a,?_⟩
  rw [BitCode.pi_enc]
  rw [show (fun i => c.enc (a i)) = BitCode.block w from funext ha,BitCode.unblock_block]

variable {F : ℕ → Params} (D : ∀ k, Fields (F k))

abbrev oppositeCode (k : ℕ) := checks (F k) (D k) zmod2Code

theorem opposite_surjective (k : ℕ) : Function.Surjective (oppositeCode D k).enc := by
  intro w
  have hb : Function.Surjective zmod2Code.enc := EncodedSampler.surjective_zmod_pow 1
  obtain ⟨u,hu⟩ := pi_word_surjective zmod2Code hb (Fintype.card (F k).Check) w
  let e := Equiv.arrowCongr (D k).checks (Equiv.refl (ZMod 2))
  refine ⟨e.symm u,?_⟩
  change ((zmod2Code.pi (Fintype.card (F k).Check)).transfer e).enc (e.symm u) = w
  rw [BitCode.transfer_enc,e.apply_symm_apply,hu]

theorem opposite_ppt (hn : ComputableInPolyTime (fun k => Fintype.card (F k).Check) encUnary encUnary) :
    IsPPTOn encUnary encBits (fun k => word (oppositeCode D k) <$>
      ProbComp.uniform ((F k).Check → ZMod 2)) := by
  have hw : HasWidth (oppositeCode D) := by
    change ComputableInPolyTime (fun k => Fintype.card (F k).Check * 1) encUnary encUnary
    simpa only [Nat.mul_one] using hn
  refine (sampleFull_ppt hw (opposite_surjective D)).congr fun k => ?_
  rw [ProbComp.eval_map,ProbComp.eval_map,eval_sampleFull,ProbComp.eval_uniform]

def oppositeStage {X Op : Type} [Finite Op] [DecidableEq Op] {i : X ↪ List Bool} (k : X → ℕ)
    (hk : ComputableInPolyTime k i encUnary)
    (hn : ComputableInPolyTime (fun k => Fintype.card (F k).Check) encUnary encUnary) :
    WordStage (Op := Op) i (fun x => oppositeCode D (k x))
      (fun x => ProbOracleComp.sample (ProbComp.uniform ((F (k x)).Check → ZMod 2))) where
  run x := ProbOracleComp.sample (word (oppositeCode D (k x)) <$>
    ProbComp.uniform ((F (k x)).Check → ZMod 2))
  ppt := ((opposite_ppt D hn).isOraclePPTOn (Operation := Op)).preprocess hk
  exact _x := ProbOracleComp.sample_map _ _

end QromOT.BatchOT.Global.SimQPT
