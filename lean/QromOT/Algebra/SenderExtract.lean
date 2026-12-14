module

public import QromOT.Algebra.Label
public import QromOT.Algebra.PassingSet
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Extracting a corrupt sender's effective messages

A malicious sender has committed its packet, and outside small bad events the
raw choices that pass its checks form `bstar + K`, where every `w ∈ K` lives
on rows with one odd difference `Dstar` (`PassingSet.passing_affine`). The
honest receiver holds a uniform passing choice `bstar + w`, sends the
correction `u = σ + π(B c(b))` and outputs
`Y j (σ j) + Hout j (σ j + u j) (B c(b))_j`.

This file proves what the simulator needs without knowing `σ`:

* the receiver's output label is `lam π Dstar (σ j + u j) (ystar j)`, a function
  of `(σ j, u j)` and public data (`label_of_correction`);
* hence the receiver's output is `effMsg u j (σ j)`, where `effMsg` is computed
  from the final packet and the correction alone (`receiver_output_eq`);
* when `B` restricted to `K` is onto, the correction is uniform whatever `σ` is
  (`correction_uniform`), and jointly with it the output is the selection by `σ`
  from `effMsg u` (`joint_law`);
* a singleton passing set never has `B` onto (`not_surjective_of_bot`).
-/

@[expose] public section

namespace QromOT.BatchOT.SenderExtract

open Finset

/-- A surjective linear map between finite modules has all fibres of the same
size: `|fibre| * |W| = |V|`. -/
theorem fibre_card_mul {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [Fintype V] [Fintype W] [DecidableEq W]
    (f : V →ₗ[R] W) (hf : Function.Surjective f) (t : W) :
    (univ.filter fun x => f x = t).card * Fintype.card W = Fintype.card V := by
  have fib (s : W) : (univ.filter fun x => f x = s).card =
      (univ.filter fun x => f x = t).card := by
    obtain ⟨x0, hx0⟩ := hf (s - t)
    refine card_bij (fun x _ => x - x0) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, hx0, sub_sub_cancel]
    · intro x _ x' _ h
      simpa using h
    · intro y hy
      refine ⟨y + x0, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      rw [map_add, hy, hx0, add_sub_cancel]
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset V)) (t := univ) (f := f)
    (fun _ _ => mem_univ _)
  rw [card_univ] at h
  rw [h, sum_congr rfl fun s _ => fib s, sum_const, card_univ, smul_eq_mul, mul_comm]

variable {L : Type*} [AddCommGroup L] [Module (ZMod 2) L] (π : L →ₗ[ZMod 2] ZMod 2)
variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The output matrix `B` (rows `B j`) as a linear map `w ↦ (⟨B j, w⟩)_j`. -/
def Bmap (B : Fin n → ι → ZMod 2) : (ι → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun w j := dot (B j) w
  map_add' w w' := by ext j; simp [dot_add]
  map_smul' c w := by ext j; simp [dot_smul]

/-- `Bv B w j = ⟨B j, w⟩`. -/
def Bv (B : Fin n → ι → ZMod 2) (w : ι → ZMod 2) : Fin n → ZMod 2 := fun j => dot (B j) w

@[simp] theorem Bmap_apply (B : Fin n → ι → ZMod 2) (w : ι → ZMod 2) :
    Bmap B w = Bv B w := rfl

variable (c0 D : ι → L) (B : Fin n → ι → ZMod 2) (bstar : ι → ZMod 2)

/-- The output labels of the reference passing choice `bstar`. -/
def ystar (j : Fin n) : L := mix (B j) (eff c0 D bstar)

/-- The output labels of the passing choice `bstar + w`. -/
def y (w : ι → ZMod 2) (j : Fin n) : L := mix (B j) (eff c0 D (bstar + w))

/-- The receiver's correction for choice `bstar + w` and selection bits `σ`. -/
def u (w : ι → ZMod 2) (σ : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun j => σ j + π (y c0 D B bstar w j)

variable {M : Type*} [AddCommGroup M]
variable (Hout : Fin n → ZMod 2 → L → M) (Y : Fin n → ZMod 2 → M) (Dstar : L)

/-- The effective message of slot `s` at position `j`, read off the final
packet `Y` and the correction `u`, with no reference to the choice or `σ`. -/
def effMsg (u : Fin n → ZMod 2) (j : Fin n) (s : ZMod 2) : M :=
  Y j s + Hout j (s + u j) (lam π Dstar (s + u j) (ystar c0 D B bstar j))

/-- The honest receiver's output at every position. -/
def receiverOut (w : ι → ZMod 2) (σ : Fin n → ZMod 2) : Fin n → M :=
  fun j => Y j (σ j) + Hout j (σ j + u π c0 D B bstar w σ j) (y c0 D B bstar w j)

variable {c0 D bstar Dstar}
variable {K : Submodule (ZMod 2) (ι → ZMod 2)}
  (hK : ∀ w ∈ K, ∀ i, w i ≠ 0 → D i = Dstar)
include hK

/-- (X1) Shifting the choice by `w ∈ K` moves output label `j` by
`⟨B j, w⟩ • Dstar`. -/
theorem y_eq {w : ι → ZMod 2} (hw : w ∈ K) (j : Fin n) :
    y c0 D B bstar w j = ystar c0 D B bstar j + Bv B w j • Dstar :=
  mix_eff_add_class (B j) c0 D bstar w (hK w hw)

/-- (X1) The public bit of output label `j` moves by `⟨B j, w⟩`. -/
theorem pi_y_eq (hπ : π Dstar = 1) {w : ι → ZMod 2} (hw : w ∈ K) (j : Fin n) :
    π (y c0 D B bstar w j) = π (ystar c0 D B bstar j) + Bv B w j := by
  rw [y_eq (c0 := c0) (bstar := bstar) B hK hw, map_add, map_smul, hπ, smul_eq_mul, mul_one]

/-- (X2) The correction is `σ + π(ystar) + B w`. -/
theorem correction (hπ : π Dstar = 1) {w : ι → ZMod 2} (hw : w ∈ K) (σ : Fin n → ZMod 2) :
    u π c0 D B bstar w σ = σ + (fun j => π (ystar c0 D B bstar j)) + Bv B w := by
  ext j
  simp only [u, Pi.add_apply, pi_y_eq (c0 := c0) (bstar := bstar) π B hK hπ hw j, add_assoc]

/-- (X3) The receiver's output label is determined by `σ j`, `u j` and the
public `ystar j`, `Dstar`. -/
theorem label_of_correction (hπ : π Dstar = 1) {w : ι → ZMod 2} (hw : w ∈ K)
    (σ : Fin n → ZMod 2) (j : Fin n) :
    y c0 D B bstar w j =
      lam π Dstar (σ j + u π c0 D B bstar w σ j) (ystar c0 D B bstar j) := by
  have hy := y_eq (c0 := c0) (bstar := bstar) B hK hw j
  have : σ j + u π c0 D B bstar w σ j = π (ystar c0 D B bstar j + Bv B w j • Dstar) := by
    simp only [u, ← add_assoc, zmod2_add_self, zero_add, hy]
  rw [this, lam_pi_add_smul π hπ, hy]

/-- (X4) The receiver's real output equals the effective message, computed from
the packet and the correction, in slot `σ j`. -/
theorem receiver_output_eq (hπ : π Dstar = 1) {w : ι → ZMod 2} (hw : w ∈ K)
    (σ : Fin n → ZMod 2) (j : Fin n) :
    Y j (σ j) + Hout j (σ j + u π c0 D B bstar w σ j) (y c0 D B bstar w j) =
      effMsg π c0 D B bstar Hout Y Dstar (u π c0 D B bstar w σ) j (σ j) := by
  rw [effMsg, ← label_of_correction (c0 := c0) (bstar := bstar) π B hK hπ hw σ j]

/-- (X5) Under a uniform passing choice, the correction is uniform whatever `σ`
is, provided `B` restricted to `K` is onto. -/
theorem correction_uniform [Fintype K] (hπ : π Dstar = 1)
    (hsurj : Function.Surjective ((Bmap B).domRestrict K))
    (σ v : Fin n → ZMod 2) :
    (univ.filter fun w : K => u π c0 D B bstar w σ = v).card * 2 ^ n = Fintype.card K := by
  have h := fibre_card_mul ((Bmap B).domRestrict K) hsurj
    (v - σ - fun j => π (ystar c0 D B bstar j))
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  rw [← h]
  congr 1
  refine congrArg card (filter_congr fun w _ => ?_)
  rw [LinearMap.domRestrict_apply, Bmap_apply,
    correction (c0 := c0) (bstar := bstar) π B hK hπ w.2 σ, sub_sub, eq_sub_iff_add_eq,
    add_comm]

/-- (X6) The joint law of the correction and the receiver's output: the
correction is uniform, and the output is the selection by `σ` from the
effective messages computed from that correction. -/
theorem joint_law [Fintype K] [DecidableEq M] (hπ : π Dstar = 1)
    (hsurj : Function.Surjective ((Bmap B).domRestrict K))
    (σ v : Fin n → ZMod 2) (out : Fin n → M) :
    (univ.filter fun w : K => u π c0 D B bstar w σ = v ∧
        (fun j => Y j (σ j) + Hout j (σ j + u π c0 D B bstar w σ j)
          (y c0 D B bstar w j)) = out).card * 2 ^ n =
      if out = (fun j => effMsg π c0 D B bstar Hout Y Dstar v j (σ j))
      then Fintype.card K else 0 := by
  have hout (w : K) (hu : u π c0 D B bstar w σ = v) :
      (fun j => Y j (σ j) + Hout j (σ j + u π c0 D B bstar w σ j) (y c0 D B bstar w j)) =
        fun j => effMsg π c0 D B bstar Hout Y Dstar v j (σ j) := by
    ext j
    rw [receiver_output_eq (c0 := c0) (bstar := bstar) π B Hout Y hK hπ w.2 σ j, hu]
  split_ifs with ho
  · rw [← correction_uniform (c0 := c0) (bstar := bstar) π B hK hπ hsurj σ v]
    rw [filter_congr fun w _ => ⟨fun h => h.1, fun hu => ⟨hu, by rw [hout w hu, ho]⟩⟩]
  · rw [mul_eq_zero, card_eq_zero]
    left
    ext w
    simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro hu h
    exact ho (h.symm.trans (hout w hu))

omit hK in
/-- (X7) A singleton passing set never has `B` onto (when there is an output). -/
theorem not_surjective_of_bot (hK0 : K = ⊥) (hn : 0 < n) :
    ¬ Function.Surjective ((Bmap B).domRestrict K) := by
  intro hs
  obtain ⟨w, hw⟩ := hs (fun _ => 1)
  have hw0 : (w : ι → ZMod 2) = 0 := by
    have hmem := w.2
    subst hK0
    exact (Submodule.mem_bot _).1 hmem
  have := congrFun hw ⟨0, hn⟩
  simp [LinearMap.domRestrict_apply, hw0, Bv] at this

end QromOT.BatchOT.SenderExtract

