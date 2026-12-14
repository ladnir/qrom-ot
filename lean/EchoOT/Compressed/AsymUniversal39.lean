import EchoOT.Compressed.AsymCorrect38
import EchoOT.Compressed.AsymStat38

/-! # Uniform binary subset sums over the Regev key encoding -/

set_option maxHeartbeats 2000000

noncomputable section
namespace EchoOT.BatchOT.FS.Growing38.Regev

open Cslib EchoOT.BatchOTq Asym Asym.Narrow
open Overlay.Sender.Delivery (bitBranch)
open scoped BigOperators Classical

/-- Decode an array of little-endian words from its fixed-length bit encoding. -/
def blocks (m t : ℕ) (ht : 0 < t) : Bits (m * t) ≃ (Fin m → ZMod (2 ^ t)) := by
  let f : Bits (m * t) → (Fin m → ZMod (2 ^ t)) :=
    fun x j => (atWord (Kernel.raw x) t j.val : ZMod (2 ^ t))
  have hsurj : Function.Surjective f := by
    intro z
    let g : ℕ → ℕ := fun j => if h : j < m then (z ⟨j, h⟩).val else 0
    refine ⟨fun i => bitBranch (emit (g (i.val / t)) t i.val), ?_⟩
    funext j
    change (atWord (Kernel.raw _) t j.val : ZMod (2 ^ t)) = z j
    rw [atWord_emit ht g j]
    simp only [g, j.isLt, ↓reduceDIte, Fin.eta]
    rw [Nat.mod_eq_of_lt (ZMod.val_lt (z j)), ZMod.natCast_zmod_val]
  have ec : Bits (m * t) ≃ (Fin m → ZMod (2 ^ t)) :=
    Fintype.equivOfCardEq (by simp [Bits, ZMod.card, ← pow_mul, Nat.mul_comm])
  exact Equiv.ofBijective f ⟨hsurj.injective_of_finite ec, hsurj⟩

@[simp] theorem blocks_apply (m t : ℕ) (ht : 0 < t) (x : Bits (m * t)) (j : Fin m) :
    blocks m t ht x j = (atWord (Kernel.raw x) t j.val : ZMod (2 ^ t)) := rfl

/-- The scalar subset sum, as computed on the actual key bits. -/
def hash (k : ℕ) (K : Bits (keySize k)) (x : Bits (samples k)) : ZMod (2 ^ width k) :=
  ∑ i : Fin (samples k), (atWord (Kernel.raw K) (width k) i.val : ZMod (2 ^ width k)) *
    ((x i).val : ZMod (2 ^ width k))




/-- Distinct binary vectors collide on exactly one key residue at any differing coordinate,
with the rest of the key held fixed. -/
theorem universal_eq (k : ℕ) (x y : Bits (samples k)) (ne : x ≠ y) :
    (𝔼 K : Bits (keySize k), if hash k K x = hash k K y then (1 : ℝ) else 0) =
      1 / (Fintype.card (ZMod (2 ^ width k)) : ℝ) := by
  classical
  let R := ZMod (2 ^ width k)
  let I := Fin (samples k)
  have hwidth : 0 < width k := by unfold width; omega
  let b : Bits (keySize k) ≃ (I → R) := blocks _ _ hwidth
  have hi : ∃ i : I, x i ≠ y i := by
    by_contra! h
    exact ne (funext h)
  obtain ⟨i, hi⟩ := hi
  let d (j : I) : R := ((x j).val : R) - ((y j).val : R)
  have unit : d i = 1 ∨ d i = -1 := by
    have hx : x i = 0 ∨ x i = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (x i)
    have hy : y i = 0 ∨ y i = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (y i)
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (hi (hx.trans hy.symm)).elim
    · right
      simp only [d, hx, hy, show (1 : ZMod 2).val = 1 by decide,
        ZMod.val_zero, Nat.cast_one, Nat.cast_zero, zero_sub]
    · left
      simp only [d, hx, hy, show (1 : ZMod 2).val = 1 by decide,
        ZMod.val_zero, Nat.cast_one, Nat.cast_zero, sub_zero]
    · exact (hi (hx.trans hy.symm)).elim
  let score (p : I → R) : R := ∑ j : I, p j * d j
  have hscore (K : Bits (keySize k)) :
      hash k K x = hash k K y ↔ score (b K) = 0 := by
    rw [← sub_eq_zero]
    unfold hash score
    simp only [d, mul_sub, Finset.sum_sub_distrib]
    rfl
  let T := {j : I // j ≠ i} → R
  let e : (I → R) ≃ R × T := Equiv.funSplitAt i R
  let rest (r : T) : R :=
    ∑ j ∈ (Finset.univ : Finset I).erase i, e.symm (0, r) j * d j
  have hexpand (a : R) (r : T) : score (e.symm (a, r)) = rest r + a * d i := by
    unfold score rest
    rw [← Finset.sum_erase_add Finset.univ (fun j : I => e.symm (a,r) j * d j)
      (Finset.mem_univ i)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hji]
    · simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have hfiber (r : T) : (𝔼 a : R, if score (e.symm (a, r)) = 0 then (1 : ℝ) else 0) =
      1 / (Fintype.card R : ℝ) := by
    have hroot : ∃ z : R, ∀ a : R, score (e.symm (a, r)) = 0 ↔ a = z := by
      rcases unit with hp | hm
      · refine ⟨-rest r, fun a => ?_⟩
        rw [hexpand, hp, mul_one]
        constructor <;> intro h <;> linear_combination h
      · refine ⟨rest r, fun a => ?_⟩
        rw [hexpand, hm, mul_neg_one]
        constructor <;> intro h <;> linear_combination -h
    obtain ⟨z, hz⟩ := hroot
    simp only [hz, Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc
    _ = 𝔼 p : R × T, if score (e.symm p) = 0 then (1 : ℝ) else 0 :=
      Fintype.expect_equiv (b.trans e) _ _ fun K => by
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hscore]
    _ = 𝔼 a : R, 𝔼 r : T, if score (e.symm (a,r)) = 0 then (1 : ℝ) else 0 :=
      expect_prod _
    _ = 𝔼 r : T, 𝔼 a : R, if score (e.symm (a,r)) = 0 then (1 : ℝ) else 0 :=
      Finset.expect_comm ..
    _ = _ := by
      simp only [hfiber, Fintype.expect_const]
      rfl

theorem universal (k : ℕ) (x y : Bits (samples k)) (ne : x ≠ y) :
    (𝔼 K : Bits (keySize k), if hash k K x = hash k K y then (1 : ℝ) else 0) ≤
      1 / (Fintype.card (ZMod (2 ^ width k)) : ℝ) :=
  (universal_eq k x y ne).le

end EchoOT.BatchOT.FS.Growing38.Regev
