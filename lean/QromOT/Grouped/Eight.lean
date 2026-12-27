module

public import QromOT.Grouped.Address
public import QromOT.Grouped.MaskTranslation
import Mathlib.Tactic.Ring

/-!
# The eight-branch address and the systematic hint

The polynomial basis uses X³ = X + 1, in increasing degree order. Address
pairs are injective at every pair of distinct branches. The tail split
needs no assumption on the parity function. Distance properties enter only
when proving that a noisy word is decoded correctly.
-/

@[expose] public section
namespace QromOT.BatchOT.Grouped.Eight

abbrev Digit := Fin 3 → ZMod 2
abbrev Pad := Fin 192 → Digit

def mul (a y : Digit) : Digit :=
  let c3 := a 1 * y 2 + a 2 * y 1
  let c4 := a 2 * y 2
  ![a 0 * y 0 + c3, a 0 * y 1 + a 1 * y 0 + c3 + c4,
    a 0 * y 2 + a 1 * y 1 + a 2 * y 0 + c4]

set_option maxHeartbeats 800000 in
theorem regular (a y : Digit) (ha : a ≠ 0) (h : mul a y = 0) : y = 0 := by
  have check : ∀ a y : Digit, a ≠ 0 → mul a y = 0 → y = 0 := by decide
  exact check a y ha h

theorem distribute (a b y z : Digit) :
    mul (a+b) (y+z) = mul a y + mul b y + (mul a z + mul b z) := by
  funext j
  fin_cases j <;> simp [mul] <;> ring

private theorem zero_of_add {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (x y : V) (h : x + y = 0) : x = y :=
  add_right_cancel (h.trans (add_self_eq_zero_of_zmod2 y).symm)

theorem difference (a b : Digit) (h : a ≠ b) :
    Function.Injective (fun y => mul a y + mul b y) := by
  intro y z e
  refine zero_of_add _ _ (regular (a+b) (y+z) (fun he => h (zero_of_add _ _ he)) ?_)
  change mul a y + mul b y = mul a z + mul b z at e
  rw [distribute, e, add_self_eq_zero_of_zmod2]

def line (a : Digit) (y : Pad) : Pad := fun j => mul a (y j)

/-- Two 576-bit pads accompany the common shift in a first packet. -/
def layout : Layout Digit (Pad × Pad) Pad where
  view a :=
    { toFun := fun p => (p.1 + line a p.2, p.2)
      invFun := fun p => (p.1 + line a p.2, p.2)
      left_inv := by intro p; simp [add_assoc, add_self_eq_zero_of_zmod2]
      right_inv := by intro p; simp [add_assoc, add_self_eq_zero_of_zmod2] }
  pair := by
    rintro a b hab ⟨x,y⟩ ⟨x',y'⟩ e
    change (x + line a y, x + line b y) = (x' + line a y', x' + line b y') at e
    obtain ⟨ha,hb⟩ := Prod.mk.inj e
    have he := congrArg₂ (· + ·) ha hb
    rw [add_add_add_comm, add_self_eq_zero_of_zmod2, zero_add,
      add_add_add_comm x', add_self_eq_zero_of_zmod2, zero_add] at he
    have : y = y' := funext fun i => difference a b hab (congrFun he i)
    subst y'
    exact Prod.ext (add_right_cancel ha) rfl

abbrev Bits (n : ℕ) := Fin n → ZMod 2
abbrev Seed := Bits 272
abbrev Low := Bits 308
abbrev Parity := Bits 36
abbrev Hint := Low × Parity
abbrev Raw := Low × Seed × Parity

/-- The raw tail splits into the 344 transmitted bits and the 272-bit seed.
The code is systematic, so only its parity part is needed here. -/
def splitTail (parity : Seed → Parity) : Raw ≃ Hint × Seed where
  toFun t := ((t.1, t.2.2 + parity t.2.1), t.2.1)
  invFun z := (z.1.1, z.2, z.1.2 + parity z.2)
  left_inv := by intro t; simp [add_assoc, add_self_eq_zero_of_zmod2]
  right_inv := by intro z; simp [add_assoc, add_self_eq_zero_of_zmod2]

theorem virtual (parity : Seed → Parity) (t : Raw) :
    (t.2.1, t.2.2 + ((splitTail parity t).1.2)) = (t.2.1, parity t.2.1) := by
  simp [splitTail, ← add_assoc, add_self_eq_zero_of_zmod2]

/-- With correct recovery of the chosen seed the receiver obtains one
label in every bit position, including when the zero mask is omitted. -/
theorem recover_label {G : Type} (v : G → Digit → Fin 3 → Seed)
    (Δ Γ : Seed) (i : G) (a : Digit) (j : Fin 3) :
    MaskTranslation.masks id 0 v Δ i a j + v i a j + a j • Γ =
      v i 0 j + a j • (Δ + Γ) := by
  simp [MaskTranslation.masks, MaskTranslation.base, smul_add, add_assoc,
    add_self_eq_zero_of_zmod2]

end QromOT.BatchOT.Grouped.Eight
