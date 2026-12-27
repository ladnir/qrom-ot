import QromOT.Grouped.Clip
import QromOT.Grouped.Retain
import QromOT.Grouped.EightShiftScore
import QromOT.Grouped.SaltedEight

/-! # Choosing the retained digit of each one-head group -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable {S : Suite}
namespace Stop


open QromOT.BatchOTq
set_option exponentiation.threshold 500

def rmsCap : ℝ := √(7 * (2:ℝ)⁻¹ ^ 431)

def danger (i : S.G) : Cells.Score Digit Triple S.Value :=
  fun T k a => if Exceptional (T ⟨.matrix,i⟩) then 0
  else worst S.parity (T ⟨.matrix,i⟩) (T ⟨.offset,()⟩) k a

theorem danger_le (i : S.G) (T : S.Book) (k : Digit → Triple) (a : Digit) :
    danger i T k a ≤ 1 := by
  unfold danger
  split
  · exact zero_le_one
  · exact (candidate_bounds ..).2

theorem danger_side (i : S.G) (T : S.Book) (a : Digit) (z : Pad)
    (v : S.Value ((S.cells i).f a z)) :
    danger i (Function.update T ((S.cells i).f a z) v) = danger i T := by
  have e₁ : (⟨.matrix,i⟩ : S.Address) ≠ (S.cells i).f a z := by intro h; cases h
  have e₂ : (⟨.offset,()⟩ : S.Address) ≠ (S.cells i).f a z := by intro h; cases h
  funext k b
  unfold danger
  rw [Function.update_of_ne e₁, Function.update_of_ne e₂]

theorem danger_mean (i : S.G) (T : S.Book) (k : Digit → Triple) (a : Digit) :
    (𝔼 x, danger i T (Function.update k a x) a ^ 2) ≤ rmsCap^2 := by
  by_cases h : Exceptional (T ⟨.matrix,i⟩)
  · simp only [danger,h,↓reduceIte,zero_pow (by decide : 2 ≠ 0),expect_const univ_nonempty]
    exact sq_nonneg _
  simp only [danger,h,↓reduceIte,rmsCap,Real.sq_sqrt (by positivity : 0 ≤ 7 * (2:ℝ)⁻¹ ^ 431)]
  exact worst_square _ _ _ _ _ h

def digits (T : S.Book) (k : S.KeysMsg) (i : S.G) :=
  danger i T ((S.cells i).keys layout T (k i))

def pickOrder (T : S.Book) (k : S.KeysMsg) : Order S :=
  fun i => sortBy (maximum (digits T k i))

def discarded (T : S.Book) (k : S.KeysMsg) (i : S.G) :=
  ∑ a ∈ univ.erase (maximum (digits T k i)), digits T k i a

def penalty (A : Ring.Matrix) : ℝ := if Exceptional A then 7 else 0

def groupCharge (T : S.Book) (k : S.KeysMsg) (i : S.G) :=
  ∑ j : Other, average (𝒰 (Kept Shifts S.G))
    (fun u => GroupLaw.error (coins.map (Eight.sample (pickOrder T k) S.parity (jointDraw T k) u i)) j)

theorem group_charge (T : S.Book) (k : S.KeysMsg) (i : S.G) :
    groupCharge T k i ≤ discarded T k i + penalty ((table T).matrix i) := by
  let A := (table T).matrix i
  let o := (table T).offset
  let keys := (S.cells i).keys layout T (k i)
  let b := maximum (digits T k i)
  have eq : groupCharge T k i = ∑ j, meanError S.parity A o keys b j := by
    refine sum_congr rfl fun j _ => ?_
    rw [average_uniform,expect_prod]
    refine expect_congr rfl fun d _ => ?_
    change (𝔼 _ : S.G → Seed → Eight.Vector, marginal S.parity A o keys b j d) = _
    rw [expect_const univ_nonempty]
  rw [eq]
  by_cases h : Exceptional A
  · have h0 : ∀ a, digits T k i a = 0 := by
      intro a
      exact ite_eq_left h
    have hm (j : Other) : meanError S.parity A o keys b j ≤ 1 :=
      expect_le univ_nonempty fun _ _ => dist_le_one _ _
    refine (sum_le_sum (fun j _ => hm j)).trans ?_
    change _ ≤ discarded T k i + penalty A
    simp [discarded,h0,penalty,h,Other]
  · have eq' : (∑ j, meanError S.parity A o keys b j) =
        ∑ a ∈ univ.erase b, candidate S.parity A o keys a b := by
      rw [sum_erase_eq_sub (mem_univ _),show candidate S.parity A o keys b b = 0 by
        simp [candidate],sub_zero]
      rw [← Fintype.sum_equiv (sortBy b).symm
        (fun x => candidate S.parity A o keys ((sortBy b).symm x) b)
        (fun a => candidate S.parity A o keys a b) (fun _ => rfl)]
      simp [Fintype.sum_option,candidate]
    rw [eq',show penalty ((table T).matrix i) = 0 from ite_eq_right h,add_zero]
    refine sum_le_sum fun a _ => ?_
    change _ ≤ if Exceptional A then 0 else worst S.parity A o keys a
    rw [ite_eq_right h]
    exact max_le_at _ _

end Stop
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
