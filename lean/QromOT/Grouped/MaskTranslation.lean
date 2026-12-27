module

public import QromOT.Algebra.Label
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import QromOT.Algebra.Sender.Proofs.DecisionCore

/-!
# Translating masks with a fixed zero-branch mask

Each group has one tuple of pads per branch. Fix the mask on branch zero,
either to its transmitted value or to zero for the short packet. The base
is that mask plus the zero pad. Translating the other pads must preserve
the pad of the retained branch, even when it is branch zero.

The final equality compares the masks and the slot labels for **all** later
linear combinations at once. It applies to independent uniform discarded
pads after the hidden oracle reads have been replaced.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.MaskTranslation

open scoped BigOperators Classical

variable {G A I L : Type*} [Zero A] [AddCommGroup L]

/-- The bases computed from the prescribed zero masks and the pads. -/
def base (w : G → I → L) (v : G → A → I → L) (p : G × I) : L :=
  w p.1 p.2 + v p.1 0 p.2

/-- For fixed pads, sampling the zero masks uniformly gives exactly the
original distribution of independently uniform base tuples. -/
def baseEquiv (v : G → A → I → L) : Equiv.Perm (G → I → L) :=
  Equiv.addRight (fun i => v i 0)

theorem baseEquiv_apply (v : G → A → I → L) (w : G → I → L) (i : G) (j : I) :
    baseEquiv v w i j = base w v (i, j) := rfl

variable [Module (ZMod 2) L] (bits : A → I → ZMod 2)

/-- The complete mask array, including the implicit entry in the short packet. -/
def masks (w : G → I → L) (v : G → A → I → L) (D : L) (i : G) (a : A) (j : I) : L :=
  base w v (i, j) + bits a j • D + v i a j

/-- In the comparison with no retained branch, slot zero stores the base
and the remaining slots store the transmitted masks. -/
def baseAndMasks (w : G → I → L) (D : L) (v : G → A → I → L) (i : G) (a : A) : I → L :=
  if a = 0 then fun j => base w v (i,j) else masks bits w v D i a

/-- Reconstruct all pads from the bases and the nonzero masks. -/
def recoverPads (w : G → I → L) (D : L) (out : G → A → I → L)
    (i : G) (a : A) (j : I) : L :=
  if a = 0 then w i j + out i 0 j else out i 0 j + bits a j • D + out i a j

/-- With every pad independent uniform, the bases and nonzero masks are jointly
uniform even for fixed zero masks and a fixed difference. -/
def honestEquiv (w : G → I → L) (D : L) : Equiv.Perm (G → A → I → L) where
  toFun := baseAndMasks bits w D
  invFun := recoverPads bits w D
  left_inv v := by
    funext i a j
    by_cases ha : a = 0
    · subst a
      simp [recoverPads, baseAndMasks, base, ← add_assoc, add_self_eq_zero_of_zmod2]
    · simp only [recoverPads, baseAndMasks, ha, ite_false, ite_true, masks]
      rw [← add_assoc, add_self_eq_zero_of_zmod2, zero_add]
  right_inv out := by
    funext i a j
    have h : base w (recoverPads bits w D out) (i,j) = out i 0 j := by
      simp [base, recoverPads, ← add_assoc, add_self_eq_zero_of_zmod2]
    by_cases ha : a = 0
    · subst a
      simpa only [baseAndMasks, ite_true] using h
    · simp only [baseAndMasks, ha, ite_false, masks, h, recoverPads]
      rw [← add_assoc, add_self_eq_zero_of_zmod2, zero_add]

variable (hzero : bits 0 = 0) (b : G → A)

include hzero in
theorem masks_zero (w : G → I → L) (v : G → A → I → L) (D : L) (i : G) :
    masks bits w v D i 0 = w i := by
  funext j
  simp [masks, base, hzero, add_assoc, add_self_eq_zero_of_zmod2]

/-- Translate by the XOR of this branch's bits and the retained branch's bits,
each multiplied by the change in difference. -/
def translate (δ : L) : Equiv.Perm (G → A → I → L) :=
  Equiv.addRight (fun i a j => (bits a j + bits (b i) j) • δ)

omit [Zero A] in
theorem translate_retained (δ : L) (v : G → A → I → L) (i : G) :
    translate bits b δ v i (b i) = v i (b i) := by
  funext j
  simp [translate, zmod2_add_self]

include hzero in
theorem translate_base (δ : L) (w : G → I → L) (v : G → A → I → L) :
    base w (translate bits b δ v) =
      eff (base w v) (fun _ => δ) (fun p => bits (b p.1) p.2) := by
  funext p
  simp [eff, base, translate, hzero, add_assoc]

include hzero in
/-- Switching the difference from Δ to Γ preserves every mask bit for bit. -/
theorem translate_masks (w : G → I → L) (v : G → A → I → L) (Δ Γ : L) :
    masks bits w (translate bits b (Δ + Γ) v) Γ = masks bits w v Δ := by
  funext i a j
  unfold masks
  rw [translate_base bits hzero b]
  let x := bits a j
  let y := bits (b i) j
  change base w v (i,j) + y • (Δ + Γ) + x • Γ +
    (v i a j + (x + y) • (Δ + Γ)) = base w v (i,j) + x • Δ + v i a j
  rw [add_smul, smul_add x Δ Γ]
  calc
    _ = (base w v (i,j) + x • Δ + v i a j) +
        (y • (Δ + Γ) + y • (Δ + Γ)) + (x • Γ + x • Γ) := by abel
    _ = _ := by simp only [add_self_eq_zero_of_zmod2, add_zero]

variable [Fintype G] [Fintype I] (π : L →ₗ[ZMod 2] ZMod 2)

/-- A caller can select a check column or an output row after seeing the packet. -/
def slots (w : G → I → L) (v : G → A → I → L) (δ : L)
    (row : G × I → ZMod 2) (slot : ZMod 2) : L :=
  lam π δ slot (mix row (base w v))

include hzero in
theorem translate_slots (w : G → I → L) (v : G → A → I → L) {δ : L} (odd : π δ = 1) :
    slots π w (translate bits b δ v) δ = slots π w v δ := by
  funext row slot
  unfold slots
  rw [translate_base bits hzero b, mix_eff_const, CorruptSender.Proofs.lam_add_smul π odd]

/-- Retained pads are arbitrary, and the corresponding entries of the random tape are unused. -/
def withRetained (fixed : G → I → L) (v : G → A → I → L) (i : G) (a : A) : I → L :=
  if a = b i then fixed i else v i a

omit [Zero A] [Fintype G] [Fintype I] in
theorem translate_withRetained (δ : L) (fixed : G → I → L) (v : G → A → I → L) :
    withRetained b fixed (translate bits b δ v) =
      translate bits b δ (withRetained b fixed v) := by
  funext i a
  by_cases ha : a = b i
  · subst a
    rw [translate_retained]
    simp [withRetained]
  · funext j
    simp [withRetained, ha, translate]

variable [Fintype A] [Fintype L]

include hzero in
/-- The joint observation of every mask and the entire slot function has
the same expectation on both sides for every fixed retained pad vector.
The slot function uses the original odd difference on both sides. -/
theorem middle (w fixed : G → I → L) (Δ Γ : L) (odd : π (Δ + Γ) = 1)
    (test : (G → A → I → L) → ((G × I → ZMod 2) → ZMod 2 → L) → ℝ) :
    let observe (D : L) (v : G → A → I → L) :=
      let pads := withRetained b fixed v
      test (masks bits w pads D) (slots π w pads (Δ + Γ))
    (𝔼 v, observe Δ v) = (𝔼 v, observe Γ v) := by
  intro observe
  refine Fintype.expect_equiv (translate bits b (Δ + Γ)) _ _ fun v => ?_
  dsimp only [observe]
  rw [translate_withRetained, translate_masks bits hzero b, translate_slots bits hzero b π _ _ odd]

end QromOT.BatchOT.Grouped.MaskTranslation
