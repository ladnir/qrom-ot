module

public import QromOT.Grouped.EightRing

/-! # Counting small differences on one residue-field factor

Multiplying the congruence by 2 and by 147 gives two integer multiples
of 21613. At radius 204 each multiplier is in {-1,0,1}. At radius 141
both are zero. The same bounds hold for the other factor by negation.
-/
@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Ring
open Ring512 (lo hi)
open Cslib Finset
open scoped Classical
set_option maxHeartbeats 600000

def Small (n : ℤ) (x : R) : Prop := ∀ i, ∃ a : ℤ, |a| ≤ n ∧ x.coeffs i = a

private theorem lattice (a b : ℤ) (h : (a : ZMod q) + c * b = 0) :
    ∃ x y : ℤ, 2*a-147*b = 21613*x ∧ 147*a+2*b = 21613*y := by
  have h₁ : ((2*a-147*b : ℤ) : ZMod q) = 0 := by
    have e : 2*c = -147 := by decide
    push_cast
    rw [sub_eq_add_neg,← neg_mul, ← e,mul_assoc,← mul_add,h,mul_zero]
  have h₂ : ((147*a+2*b : ℤ) : ZMod q) = 0 := by
    have e : 147*c = 2 := by decide
    push_cast
    rw [← e,mul_assoc,← mul_add,h,mul_zero]
  obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁
  obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₂
  exact ⟨x,y,hx,hy⟩

private theorem representation {a b : ℤ} (ha : |a| ≤ 204) (hb : |b| ≤ 204)
    (h : (a : ZMod q) + c * b = 0) :
    ∃ x y : Fin 3, a = 2*((x.val:ℤ)-1) + 147*((y.val:ℤ)-1) ∧
      b = -147*((x.val:ℤ)-1) + 2*((y.val:ℤ)-1) := by
  obtain ⟨u,v,hu,hv⟩ := lattice a b h
  rw [abs_le] at ha hb
  have uB : -2 < u ∧ u < 2 := by constructor <;> linarith
  have vB : -2 < v ∧ v < 2 := by constructor <;> linarith
  have ub : u+1 ≥ 0 ∧ (u+1).toNat < 3 := by clear * - uB; omega
  have vb : v+1 ≥ 0 ∧ (v+1).toNat < 3 := by clear * - vB; omega
  refine ⟨⟨(u+1).toNat,ub.2⟩,⟨(v+1).toNat,vb.2⟩,?_⟩
  simp only [Int.toNat_of_nonneg ub.1,Int.toNat_of_nonneg vb.1]
  constructor <;> linarith

private theorem narrow {a b : ℤ} (ha : |a| ≤ 141) (hb : |b| ≤ 141)
    (h : (a : ZMod q) + c * b = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨u,v,hu,hv⟩ := lattice a b h
  rw [abs_le] at ha hb
  have uB : -1 < u ∧ u < 1 := by constructor <;> linarith
  have vB : -1 < v ∧ v < 1 := by constructor <;> linarith
  have he : u = 0 ∧ v = 0 := by clear * - uB vB; omega
  constructor <;> linarith

theorem narrow_zero {s : ZMod q} (hs : s^2 = -1) (sign : s = c ∨ s = -c)
    (x : R) (small : Small 141 x) (zero : psi hs x = 0) : x = 0 := by
  apply eq_zero_of_lo_hi
  intro i
  have e := (psi_eq_zero_iff hs x).mp zero i
  obtain ⟨a,ha,ea⟩ := small (lo i)
  obtain ⟨b,hb,eb⟩ := small (hi i)
  rw [ea,eb] at e ⊢
  rcases sign with rfl|rfl
  · obtain ⟨rfl,rfl⟩ := narrow ha hb e
    simp
  · have := narrow ha (b := -b) (by simpa using hb) (by simpa using e)
    simp [this.1,neg_eq_zero.mp this.2]

abbrev Codes := Fin 3 → Fin 256 → Fin 3 × Fin 3

def restore (s : ZMod q) (f : Codes) : Triple := fun i =>
  let a := fun j : Fin 256 => (2:ZMod q)*((f i j).1.val - 1 : ZMod q) +
    147*((f i j).2.val - 1 : ZMod q)
  Negacyclic.ofCoeffs fun j => if h : j.val < 256 then a ⟨j.val,h⟩
    else s * a ⟨j.val-256,by omega⟩

theorem encode {s : ZMod q} (hs : s^2 = -1) (sign : s = c ∨ s = -c)
    (d : Triple) (small : ∀ i, Small 204 (d i)) (zero : Vanishes hs d) :
    ∃ f, restore s f = d := by
  have rep (i : Fin 3) (j : Fin 256) :
      ∃ x y : Fin 3, (d i).coeffs (lo j) = 2*((x.val:ZMod q)-1) + 147*((y.val:ZMod q)-1) := by
    have e := (psi_eq_zero_iff hs _).mp (zero i) j
    obtain ⟨a,ha,ea⟩ := small i (lo j)
    obtain ⟨b,hb,eb⟩ := small i (hi j)
    rw [ea,eb] at e
    obtain ⟨x,y,hx⟩ : ∃ x y : Fin 3, a = 2*((x.val:ℤ)-1) + 147*((y.val:ℤ)-1) := by
      rcases sign with rfl|rfl
      · obtain ⟨x,y,hx,_⟩ := representation ha hb e
        exact ⟨x,y,hx⟩
      · obtain ⟨x,y,hx,_⟩ := representation ha (b := -b) (by simpa using hb) (by simpa using e)
        exact ⟨x,y,hx⟩
    exact ⟨x,y,by rw [ea,hx]; push_cast; rfl⟩
  choose u v huv using rep
  let f : Codes := fun i j => (u i j,v i j)
  refine ⟨f,funext fun i => sub_eq_zero.mp (eq_zero_of_lo_hi _ (fun j => ?_))⟩
  have e := (psi_eq_zero_iff hs _).mp (zero i) j
  have he : s * (d i).coeffs (lo j) = (d i).coeffs (hi j) := by
    rw [eq_neg_of_add_eq_zero_left e,mul_neg,← mul_assoc,← sq,hs]
    ring
  change (restore s f i).coeffs (lo j) - (d i).coeffs (lo j) = 0 ∧
    (restore s f i).coeffs (hi j) - (d i).coeffs (hi j) = 0
  constructor
  · apply sub_eq_zero.mpr
    rw [huv i j]
    simp [restore,f,lo,j.isLt]
  · apply sub_eq_zero.mpr
    rw [← he,huv i j]
    simp [restore,f,hi]

end QromOT.BatchOT.Grouped.Eight.Ring
