import QromOT.Grouped.EightPacketLocal
import QromOT.Grouped.SaltedEight

/-! # Averaging the fresh shift before the adaptive packet choice -/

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

theorem card_digit : Fintype.card Digit = 8 := by
  simp [Digit,ZMod.card]

def sortBy (b : Digit) : Digit ≃ Option Other :=
  let e := Fintype.equivOfCardEq (α := Digit) (β := Option Other)
    (by rw [card_digit,Fintype.card_option,Fintype.card_fin])
  e.trans (Equiv.swap (e b) none)

@[simp] theorem sortBy_self (b : Digit) : sortBy b b = none := by
  simp [sortBy]

def maximum (f : Digit → ℝ) := (exists_max_image univ f univ_nonempty).choose

theorem max_le_at (f : Digit → ℝ) (a : Digit) : f a ≤ f (maximum f) :=
  (exists_max_image univ f univ_nonempty).choose_spec.2 a (mem_univ a)

theorem resample {I : Type} [DecidableEq I] [Fintype I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] (a : I) (f : (∀ i, X i) → ℝ) :
    (𝔼 d, f d) = 𝔼 d, 𝔼 v, f (Function.update d a v) := by
  let e := (show Function.Involutive (fun p : (∀ i, X i) × X a =>
    (Function.update p.1 a p.2,p.1 a)) from by
      rintro ⟨d,v⟩
      simp [Function.update_idem]).toPerm
  have he := Fintype.expect_equiv e (fun p => f (Function.update p.1 a p.2)) (fun p => f p.1)
    (fun _ => rfl)
  rw [expect_prod,expect_prod] at he
  simpa only [expect_const univ_nonempty] using he.symm

variable (parity : Seed → Parity) (A : Ring.Matrix) (o : R × R)
  (k : Digit → Triple)

def marginal (b : Digit) (j : Other) (d : Shifts) :=
  GroupLaw.error (coins.map (Eight.sample (fun _ : Unit => sortBy b) parity
    (Ring.normal A o (fun a => (k a,d a))) ((),0) ())) j

def meanError (b : Digit) (j : Other) := 𝔼 d, marginal parity A o k b j d

theorem shift_square (a b : Digit) (j : Other) (h : sortBy b a = some j)
    (good : ¬ Exceptional A) :
    (𝔼 x, meanError parity A o (Function.update k a x) b j ^ 2) ≤ (2:ℝ)⁻¹ ^ 431 := by
  let F := fun x d => marginal parity A o (Function.update k a x) b j d
  refine le_trans (b := 𝔼 x, 𝔼 d, F x d ^ 2)
    (expect_le_expect fun x _ => sq_expect_le (F x)) ?_
  rw [expect_comm]
  rw [resample (X := fun _ : Digit => FieldVector) a (fun d => 𝔼 x, F x d ^ 2)]
  refine expect_le univ_nonempty fun d _ => ?_
  rw [expect_comm]
  have u := Ring.one_head (fun _ : Unit => sortBy b) parity A o
    (fun i => (k i,d i)) () j (((),0) : Kept Unit Unit) good
  dsimp only at u
  rw [← h, Equiv.symm_apply_apply,average_uniform,expect_prod] at u
  refine le_trans (le_of_eq ?_) u
  refine expect_congr rfl fun x _ => expect_congr rfl fun v _ => ?_
  have upd : (fun i => (Function.update k a x i, Function.update d a v i)) =
      Function.update (fun i => (k i,d i)) a (x,v) := by
    funext i
    by_cases hi : i = a <;> simp [hi]
  dsimp only [F,marginal]
  rw [upd]

def candidate (a b : Digit) : ℝ :=
  match sortBy b a with
  | none => 0
  | some j => meanError parity A o k b j

theorem candidate_bounds (a b : Digit) :
    candidate parity A o k a b ∈ Set.Icc (0:ℝ) 1 := by
  unfold candidate
  split
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨expect_nonneg fun _ _ => dist_nonneg,
      expect_le univ_nonempty fun _ _ => dist_le_one _ _⟩

def worst (a : Digit) :=
  candidate parity A o k a (maximum (candidate parity A o k a))

/-- The receiver may influence which branch must be retained. For each
discarded digit, only the other seven choices contribute. -/
theorem worst_square (a : Digit) (good : ¬ Exceptional A) :
    (𝔼 x, worst parity A o (Function.update k a x) a ^ 2) ≤ 7 * (2:ℝ)⁻¹ ^ 431 := by
  let F := fun x => candidate parity A o (Function.update k a x) a
  refine le_trans (b := 𝔼 x, ∑ b ∈ univ.erase a, (F x b)^2)
    (expect_le_expect fun x _ => ?_) ?_
  · by_cases hm : maximum (F x) = a
    · change F x (maximum (F x)) ^ 2 ≤ _
      rw [hm,show F x a = 0 by simp [F,candidate],zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg fun _ _ => sq_nonneg _
    · exact single_le_sum (f := fun b => (F x b)^2) (fun _ _ => sq_nonneg _)
        (mem_erase.mpr ⟨hm,mem_univ _⟩)
  rw [expect_sum_comm]
  refine (sum_le_sum (g := fun _ => (2:ℝ)⁻¹ ^ 431) fun b hb => ?_).trans_eq ?_
  · cases h : sortBy b a with
    | none => exact ((mem_erase.mp hb).1 ((sortBy b).injective
        ((sortBy_self b).trans h.symm))).elim
    | some j =>
      simp only [F,candidate,h]
      exact shift_square parity A o k a b j h good
  · simp [card_erase_of_mem]
end Stop
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
