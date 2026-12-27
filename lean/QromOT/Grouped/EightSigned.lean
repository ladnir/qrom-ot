import QromOT.Grouped.EightBlockMGF
import QromOT.Grouped.EightSimplex

/-! # Signed tests of the actual positions in a decoding witness -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Cslib QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOTq
open scoped BigOperators Matrix
set_option synthInstance.maxSize 3000
open Fallback


def polarity (b : Bool) : ℝ := if b then 1 else -1

theorem abs_polarity (b : Bool) : |polarity b| = 1 := by cases b <;> norm_num [polarity]

def place (i : Pos) : Axis := Fin.castLE (by decide) i

theorem place_inj : Function.Injective place := fun _ _ h => Fin.ext (congrArg (fun i : Axis => i.val) h)

variable {J : Finset Pos}

def atPos (i : J) := place i.val

theorem atPos_inj : Function.Injective (@atPos J) :=
  place_inj.comp Subtype.val_injective

def signs (b : J → Bool) (k : Axis) := ∑ i : J, if atPos i = k then polarity (b i) else 0

theorem signs_at (b : J → Bool) (i : J) : signs b (atPos i) = polarity (b i) := by
  simp [signs,atPos_inj.eq_iff]

theorem signs_miss (b : J → Bool) (k : Axis) (h : ∀ i : J, atPos i ≠ k) :
    signs b k = 0 := by simp [signs,h]

theorem signed_sum (b : J → Bool) (f : Axis → ℝ → ℝ) (h : ∀ k, f k 0 = 0) :
    ∑ i, f i (signs b i) = ∑ i, f (atPos i) (polarity (b i)) := by
  let U := (univ : Finset J).image atPos
  rw [← sum_subset (subset_univ U) (by
    intro k _ hk
    rw [signs_miss b k (fun i e => hk (mem_image.mpr ⟨i,mem_univ _,e⟩)),h])]
  unfold U
  rw [sum_image atPos_inj.injOn]
  simp only [signs_at]

theorem signs_sq (b : J → Bool) : normSq (signs b) = J.card := by
  rw [normSq,signed_sum b (fun _ x => x^2) (by simp)]
  have ht (a : Bool) : polarity a ^ 2 = 1 := by cases a <;> norm_num [polarity]
  simp [ht]

theorem signs_mass (b : J → Bool) : ∑ i, |signs b i| = J.card := by
  rw [signed_sum b (fun _ x => |x|) (by simp)]
  simp [abs_polarity]

theorem project_eq (b : J → Bool) (a : ZRing) :
    project (signs b) a = ∑ i, polarity (b i) * (a.coeffs (atPos i) : ℝ) :=
  signed_sum b (fun i x => x * (a.coeffs i : ℝ)) (by simp)

def flip (b : Bool) (v : ZMod q) : Fin q :=
  if b then Fin.rev ((ZMod.finEquiv q).symm v) else (ZMod.finEquiv q).symm v

theorem flip_inj (b : Bool) : Function.Injective (flip b) := by
  cases b
  · exact (ZMod.finEquiv q).symm.injective
  · exact Fin.rev_injective.comp (ZMod.finEquiv q).symm.injective

theorem flip_le (b : Bool) (v : ZMod q) (r : Fin 4) :
    ((flip b v).val : ℝ) ≤ polarity b * (err v r : ℝ) + 10808 := by
  have h : ((ZMod.finEquiv q).symm v).val = v.val := rfl
  have k : v.val < 21613 := v.val_lt
  have a : (r.val : ℝ) < 4 := by exact_mod_cast r.isLt
  cases b
  · simp only [flip,polarity,Bool.false_eq_true,ite_false,h,err]
    norm_num
    linarith [(Nat.cast_nonneg (α:=ℝ) r.val)]
  · simp only [flip,polarity,ite_true,Fin.val_rev,h,err,q]
    rw [show 21613 - (v.val+1) = 21612 - v.val by omega,Nat.cast_sub (by omega)]
    norm_num
    linarith [(Nat.cast_nonneg (α:=ℝ) r.val)]

def meets (b : J → Bool) (a : ZRing) (v : J → ZMod q) : Prop :=
  (∑ i, ((flip (b i) (v i)).val : ℝ)) + J.card ≤
    4 * (project (signs b) a / 308) - 10804 * J.card

theorem sign_witness (a : ZRing) (r : Jitter) (v : FieldVector)
    (h : J.card * modulus ≤ ∑ i ∈ J, magnitude a v r i) :
    ∃ b : J → Bool, meets b a (fun i => v i.val) := by
  let D (i : J) := a.coeffs (atPos i) - tailErr v r i.val
  let b (i : J) := decide (0 ≤ D i)
  have E (i : J) : (magnitude a v r i.val : ℝ) =
      4 * (polarity (b i) * (a.coeffs (atPos i) : ℝ) -
        77 * (polarity (b i) * (err (v i.val) (r i.val) : ℝ))) := by
    change ((4 * (D i).natAbs : ℕ) : ℝ) = _
    have K : |(D i : ℝ)| = polarity (b i) * (D i : ℝ) := by
      by_cases e : 0 ≤ D i
      · simp [b,e,polarity,abs_of_nonneg (Int.cast_nonneg_iff.mpr e : (0:ℝ) ≤ D i)]
      · simp [b,e,polarity,abs_of_neg (Int.cast_lt_zero.mpr (lt_of_not_ge e) : (D i:ℝ) < 0)]
    rw [Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,K]
    unfold D tailErr
    push_cast
    ring
  have H : (J.card:ℝ) * (308*21613) ≤ ∑ i : J, (magnitude a v r i.val : ℝ) := by
    rw [← sum_attach J (magnitude a v r)] at h
    unfold modulus half at h
    change J.card * (308*21613) ≤ ∑ i : J, magnitude a v r i.val at h
    exact_mod_cast h
  have T := sum_le_sum (s:=univ) (fun i _ => flip_le (b i) (v i.val) (r i.val))
  refine ⟨b, ?_⟩
  unfold meets
  rw [project_eq]
  simp only [E,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_coe] at H T
  linarith only [H,T]

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
