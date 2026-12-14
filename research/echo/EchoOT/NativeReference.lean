module

public import EchoOT.LocalUC
import all EchoOT.LocalUC
import all EchoOT.CircuitPort

/-!
# Inaccessible reference registers in a native execution

Each controller acts only on its own memory. The complete native observation on
an arbitrary joint input is therefore a sum over conditional inputs to the two
controllers. The reference dimension never enters either controller's work budget.
-/
public section
namespace EchoOT.LocalUC.NativeReference
open Finset
open scoped BigOperators ENNReal
variable {O : Oracle} (Z A : Controller O) {n : ℕ} {R : Type} [Fintype R]

noncomputable def slice (r : R) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    EuclideanSpace ℂ (Joint Z A n Unit) :=
  WithLp.toLp 2 (fun (z,a,_) => v (z,a,r))

theorem weight (v : EuclideanSpace ℂ (Joint Z A n R)) :
    ∑ r, ‖slice Z A r v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_unique, slice]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]

theorem slice_env (r : R) (x : Word) (H : O.Table n) (o : Z.Outcome n x)
    (v : EuclideanSpace ℂ (Joint Z A n R)) :
    slice Z A r (envBranch Z A x H o v) = envBranch Z A x H o (slice Z A r v) := by
  ext ⟨z,a,u⟩
  rfl

theorem slice_side (r : R) (x : Word) (H : O.Table n) (o : A.Outcome n x)
    (v : EuclideanSpace ℂ (Joint Z A n R)) :
    slice Z A r (sideBranch Z A x H o v) = sideBranch Z A x H o (slice Z A r v) := by
  ext ⟨z,a,u⟩
  rfl

theorem slice_pad (S : Controller O) (h : A.workspace n ≤ S.workspace n)
    (r : R) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    slice Z S r (padAuxiliary Z A S h v) = padAuxiliary Z A S h (slice Z A r v) := by
  ext ⟨z,a,u⟩
  rfl


/-- Exact observation identity through every environment/side activation, including
clock exhaustion, ideal writes, and queries after delivery. -/
theorem accept_slices {T : Type} (M : Endpoint O n T) (pub : Word)
    (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    accept Z A M pub s v = ∑ r, accept Z A M pub s (slice Z A r v) := by
  refine accept.induct Z A M pub (fun s v =>
    accept Z A M pub s v = ∑ r, accept Z A M pub s (slice Z A r v)) ?_ ?_ ?_ ?_ s v
  · intro s v owner left
    simp [accept_environment Z A M pub s _ owner, left]
  · intro s v owner left x ih
    simp only [accept_environment Z A M pub s _ owner, left, ↓reduceIte]
    rw [sum_comm]
    apply sum_congr rfl
    intro o _
    cases h : envStep M s (EnvAction.decode (List.ofFn o)) with
    | done b =>
      cases b
      · simp
      · simpa only [↓reduceIte, slice_env] using (weight Z A (envBranch Z A x s.table o v)).symm
    | resume next =>
      simpa only [slice_env] using ih o next h
  · intro s v owner left ih
    simpa only [accept_side Z A M pub s _ owner, left, ↓reduceIte] using ih
  · intro s v owner left x ih
    simp only [accept_side Z A M pub s _ owner, left, ↓reduceIte]
    rw [sum_comm]
    apply sum_congr rfl
    intro o _
    simpa only [slice_side] using ih o


private theorem env_smul (x : Word) (H : O.Table n) (o : Z.Outcome n x)
    (a : ℂ) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    envBranch Z A x H o (a • v) = a • envBranch Z A x H o v := by
  simp [envBranch, Controller.branch]
private theorem side_smul (x : Word) (H : O.Table n) (o : A.Outcome n x)
    (a : ℂ) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    sideBranch Z A x H o (a • v) = a • sideBranch Z A x H o v := by
  simp [sideBranch, Controller.branch]

theorem accept_smul {T : Type} (M : Endpoint O n T) (pub : Word) (a : ℂ)
    (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    accept Z A M pub s (a • v) = ‖a‖ ^ 2 * accept Z A M pub s v := by
  refine accept.induct Z A M pub (fun s v => accept Z A M pub s (a • v) =
      ‖a‖ ^ 2 * accept Z A M pub s v) ?_ ?_ ?_ ?_ s v
  · intro s v owner left
    simp [accept_environment Z A M pub s _ owner, left]
  · intro s v owner left x ih
    simp only [accept_environment Z A M pub s _ owner, left, ↓reduceIte, mul_sum, env_smul]
    apply sum_congr rfl
    intro o _
    cases h : envStep M s (EnvAction.decode (List.ofFn o)) with
    | done b => cases b <;> simp [norm_smul, mul_pow]
    | resume next => exact ih o next h
  · intro s v owner left ih
    simpa only [accept_side Z A M pub s _ owner, left, ↓reduceIte] using ih
  · intro s v owner left x ih
    simp only [accept_side Z A M pub s _ owner, left, ↓reduceIte, mul_sum, side_smul]
    exact sum_congr rfl (fun o _ => ih o)

open Cslib

private theorem avg_sum {X J : Type} [Fintype J] (law : PMF X) (f : J → X → ℝ≥0∞) :
    Instance.average law (fun x => ∑ j, f j x) = ∑ j, Instance.average law (f j) := by
  unfold Instance.average
  simp only [Finset.mul_sum]
  exact Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)

private theorem avg_mul {X : Type} (law : PMF X) (k : ℝ≥0∞) (f : X → ℝ≥0∞) :
    Instance.average law (fun x => k * f x) = k * Instance.average law f := by
  unfold Instance.average
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro x
  ring

private theorem avg_bound {X : Type} (law : PMF X) (f : X → ℝ≥0∞) (k : ℝ≥0∞)
    (bound : ∀ x, f x ≤ k) : Instance.average law f ≤ k := by
  calc
    _ ≤ ∑' x, law x * k := tsum_le_tsum (fun x => mul_le_mul_right (bound x) _)
    _ = k := by rw [ENNReal.tsum_mul_right, law.tsum_coe, one_mul]

variable (I : Instance O) (C : Finset (Fin 2))

private theorem terminal_slices {T : Type} (M : Endpoint O n T) (pub : Word)
    (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    ENNReal.ofReal (accept Z A M pub s v) =
      ∑ r, ENNReal.ofReal (accept Z A M pub s (slice Z A r v)) := by
  rw [accept_slices Z A M pub s v, ENNReal.ofReal_sum_of_nonneg]
  exact fun _ _ => (accept_bounds ..).1

set_option maxHeartbeats 1000000 in
theorem real_slices (v : EuclideanSpace ℂ (Joint Z A n R)) :
    I.realAccept n C Z A v = ∑ r, I.realAccept n C Z A (slice Z A r v) := by
  unfold Instance.realAccept
  simp_rw [terminal_slices Z A _ _ _ v]
  simp only [avg_sum]
  apply ENNReal.toReal_sum
  intro r _
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ‖slice Z A r v‖ ^ 2))
  apply avg_bound
  intro pub
  apply avg_bound
  intro H
  apply avg_bound
  intro tapes
  exact ENNReal.ofReal_le_ofReal (accept_bounds ..).2

set_option maxHeartbeats 1000000 in
theorem ideal_slices (v : EuclideanSpace ℂ (Joint Z A n R)) :
    I.idealAccept n C Z A v = ∑ r, I.idealAccept n C Z A (slice Z A r v) := by
  unfold Instance.idealAccept
  simp_rw [terminal_slices Z A _ _ _ v]
  simp only [avg_sum]
  apply ENNReal.toReal_sum
  intro r _
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ‖slice Z A r v‖ ^ 2))
  apply avg_bound
  intro pub
  apply avg_bound
  intro H
  exact ENNReal.ofReal_le_ofReal (accept_bounds ..).2


theorem real_smul (a : ℂ) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    I.realAccept n C Z A (a • v) = ‖a‖ ^ 2 * I.realAccept n C Z A v := by
  unfold Instance.realAccept
  simp_rw [accept_smul, ENNReal.ofReal_mul (sq_nonneg _)]
  simp only [avg_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]

theorem ideal_smul (a : ℂ) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    I.idealAccept n C Z A (a • v) = ‖a‖ ^ 2 * I.idealAccept n C Z A v := by
  unfold Instance.idealAccept
  simp_rw [accept_smul, ENNReal.ofReal_mul (sq_nonneg _)]
  simp only [avg_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]

private theorem pad_smul (S : Controller O) (h : A.workspace n ≤ S.workspace n)
    (a : ℂ) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    padAuxiliary Z A S h (a • v) = a • padAuxiliary Z A S h v := by
  apply (sideOrder Z S).injective
  simp only [padAuxiliary, map_smul, LinearIsometryEquiv.apply_symm_apply]
  ext ⟨zr,i⟩
  simp [Cslib.Quantum.embedState, mul_ite]

/-- A bound uniform over the two controllers' normalized advice covers every larger
external reference at the very same error. -/
theorem arbitrary_reference (S : Controller O) (room : A.workspace n ≤ S.workspace n)
    (ε : ℝ) (unit_bound : ∀ u : EuclideanSpace ℂ (Joint Z A n Unit), ‖u‖ = 1 →
      |I.realAccept n C Z A u - I.idealAccept n C Z S (padAuxiliary Z A S room u)| ≤ ε)
    (v : EuclideanSpace ℂ (Joint Z A n R)) (unit : ‖v‖ = 1) :
    |I.realAccept n C Z A v - I.idealAccept n C Z S (padAuxiliary Z A S room v)| ≤ ε := by
  have scale (u : EuclideanSpace ℂ (Joint Z A n Unit)) :
      |I.realAccept n C Z A u - I.idealAccept n C Z S (padAuxiliary Z A S room u)| ≤ ‖u‖ ^ 2 * ε := by
    by_cases zero : ‖u‖ = 0
    · have hu := norm_eq_zero.mp zero
      subst u
      simpa only [zero_smul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, sub_self, abs_zero] using
        show |I.realAccept n C Z A ((0 : ℂ) • (0 : EuclideanSpace ℂ (Joint Z A n Unit))) -
            I.idealAccept n C Z S (padAuxiliary Z A S room ((0 : ℂ) • 0))| ≤ (0 : ℝ) from by
          rw [real_smul, pad_smul, ideal_smul]; simp
    let a : ℂ := (‖u‖⁻¹ : ℝ)
    have ha : ‖a‖ = ‖u‖⁻¹ := by simp [a]
    have normal : ‖a • u‖ = 1 := by rw [norm_smul, ha, inv_mul_cancel₀ zero]
    have h := unit_bound (a • u) normal
    rw [real_smul, pad_smul, ideal_smul, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), ha,
      inv_pow] at h
    have scaled := mul_le_mul_of_nonneg_left h (sq_nonneg ‖u‖)
    simpa only [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ zero), one_mul] using scaled
  rw [real_slices Z A, ideal_slices Z S, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r, ‖slice Z A r v‖ ^ 2 * ε := sum_le_sum fun r _ => by rw [slice_pad]; exact scale _
    _ = _ := by rw [← sum_mul, weight, unit, one_pow, one_mul]


/-- A corruption-case comparison uses a joint state on the two actual controller
workspaces and a trivial external reference. -/
def CaseBound (I : Instance O) (C : Finset (Fin 2)) (Z A S : Controller O)
    (room : ∀ i, A.workspace i ≤ S.workspace i) (ε : ℕ → NNReal) : Prop :=
  ∀ i (v : EuclideanSpace ℂ (Joint Z A i Unit)), ‖v‖ = 1 →
    |I.realAccept i C Z A v - I.idealAccept i C Z S (padAuxiliary Z A S (room i) v)| ≤ ε i

/-- A single uniform controller for all three cases suffices. Each case may have its
own negligible function. The functions are uniform over joint auxiliary inputs. -/
theorem realizes_iff_cases (I : Instance O) :
    Realizes I ↔
      ∀ A : Controller O, ∃ (S : Controller O) (room : ∀ i, A.workspace i ≤ S.workspace i),
      ∀ Z : Controller O, ∀ C ∈ ([∅, {0}, {1}] : List (Finset (Fin 2))),
      ∃ ε : ℕ → NNReal, Cslib.Crypto.Negligible ε ∧ CaseBound I C Z A S room ε := by
  constructor
  · intro uc A
    obtain ⟨S, room, bound⟩ := uc A
    refine ⟨S, room, fun Z C hc => ?_⟩
    obtain ⟨ε, neg, h⟩ := bound Z
    have size : C.card ≤ 1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> decide
    exact ⟨ε, neg, fun i v normal => h i C size Unit v normal⟩
  · intro casesBound A
    obtain ⟨S, room, bound⟩ := casesBound A
    refine ⟨S, room, fun Z => ?_⟩
    obtain ⟨εn, hn, bn⟩ := bound Z ∅ (by simp)
    obtain ⟨εs, hs, bs⟩ := bound Z {0} (by simp)
    obtain ⟨εr, hr, br⟩ := bound Z {1} (by simp)
    refine ⟨fun i => εn i + εs i + εr i, (hn.add hs).add hr, ?_⟩
    intro i C hc R _ v normal
    apply arbitrary_reference Z A I C S (room i) _ _ v normal
    intro u hu
    have cover : ∀ c : Finset (Fin 2), c.card ≤ 1 → c = ∅ ∨ c = {0} ∨ c = {1} := by decide
    rcases cover C hc with rfl | rfl | rfl
    · exact (bn i u hu).trans (by simp only [NNReal.coe_add]; linarith [NNReal.coe_nonneg (εn i), NNReal.coe_nonneg (εs i), NNReal.coe_nonneg (εr i)])
    · exact (bs i u hu).trans (by simp only [NNReal.coe_add]; linarith [NNReal.coe_nonneg (εn i), NNReal.coe_nonneg (εs i), NNReal.coe_nonneg (εr i)])
    · exact (br i u hu).trans (by simp only [NNReal.coe_add]; linarith [NNReal.coe_nonneg (εn i), NNReal.coe_nonneg (εs i), NNReal.coe_nonneg (εr i)])

end EchoOT.LocalUC.NativeReference
