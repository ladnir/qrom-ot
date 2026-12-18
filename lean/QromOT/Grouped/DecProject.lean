import QromOT.Grouped.DecMatrix
import CslibFrontier.Probability.Product.Split

/-! # Restricting the batch decryption guarantee to one head per group -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 600000
variable {P : Params} {S : Shape P}

namespace Decoding
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

open PublicRun (Correct)
open QromOT.BatchOTq.Receiver.Rows
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (mean across)


variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype X]
def iid (I : Type) [Fintype I] (p : PMF X) := pi (fun _ : I => p)

theorem project (p : PMF X) {e : I → J} (he : Function.Injective e)
    (f : (I → X) → ℝ) :
    average (iid I p) f = average (iid J p) (fun v => f (v ∘ e)) := by
  have h : (iid J p).map (fun v => v ∘ e) = iid I p :=
    pi_map_comp_injective (fun _ : J => p) he
  rw [← h,average_map]

theorem iid_eq (p : PMF X) (f : (I → X) → ℝ) :
    average (iid I p) f = averagePi p f := by
  simp only [average,iid,pi_apply,ENNReal.toReal_prod,averagePi]

omit [DecidableEq I] in
theorem sampled (p : ProbComp X) :
    (samplePi (ι := I) p).eval = iid I p.eval := by
  ext
  rw [iid,samplePi_eval,pi_apply]

variable (D : P.Sound) [Nonempty P.RowPub] (b : I → ZMod 2) (μ : I → ZMod 2 → P.L)
    (other : I → P.Key) (e : I ↪ P.Row)
include e in
theorem smaller :
    (𝔼 A, 𝔼 U, 𝔼 d₀, 𝔼 d₁,
      average (iid I P.keyLaw) fun y => average (iid I P.encLaw) fun x =>
        failure (P := P) b μ other A U (P.offset d₀ d₁) y x) ≤ D.decFail := by
  let B := Function.extend e b 0
  let L := Function.extend e μ 0
  let K := Function.extend e other 0
  refine le_trans ?_ (D.dec_correct B L K)
  rw [← average_uniform,← average_uniform]
  have h : (𝒰 (I → P.RowPub)) = iid I (𝒰 P.RowPub) := pi_uniformOfFintype.symm
  rw [h,project _ e.injective]
  have h' : iid P.Row (𝒰 P.RowPub) = (𝒰 (P.Row → P.RowPub)) := pi_uniformOfFintype
  rw [h']
  refine average_mono _ fun A => expect_le_expect fun U _ =>
    expect_le_expect fun d₀ _ => expect_le_expect fun d₁ _ => ?_
  rw [project _ e.injective,← iid_eq]
  refine average_mono _ fun y => ?_
  rw [project _ e.injective,← iid_eq]
  refine average_mono _ fun x => ?_
  unfold failure
  split
  · next h =>
      obtain ⟨i,h⟩ := h
      refine le_of_eq (Eq.symm (ite_eq_left ?_))
      exact ⟨e i,by simpa only [B,L,K,e.injective.extend_apply,Function.comp_apply] using h⟩
  · split <;> norm_num

end Decoding
end QromOT.BatchOT.Grouped.Shape.Encoding
