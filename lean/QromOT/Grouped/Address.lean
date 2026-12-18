module

public import QromOT.Algebra.Label

/-!
# Two-level key addresses for binary and four-way choices

A branch sees an inner pad and a mask for the outer address. A pair of
distinct inner pads determines the complete public pad data. The four-way
layout uses the polynomial basis 1,X with X² = X + 1.
-/

@[expose] public section

namespace QromOT.BatchOT.Grouped

/-- The two bijections used by honest sampling and by the pairwise
freshness argument, respectively. The latter only needs injectivity. -/
structure Layout (A D P : Type*) where
  view : A → D ≃ P × P
  pair : ∀ {a b : A}, a ≠ b →
    Function.Injective (fun d => ((view a d).1, (view b d).1))

namespace Layout

variable {A D P K : Type*}

def binary (P : Type*) : Layout (ZMod 2) (ZMod 2 → P) P where
  view a :=
    { toFun := fun d => (d a, d (a + 1))
      invFun := fun p b => if b = a then p.1 else p.2
      left_inv := by
        intro d
        funext b
        change (if b = a then d a else d (a + 1)) = d b
        split
        · subst b; rfl
        · have : ∀ a b : ZMod 2, b ≠ a → b = a + 1 := by decide
          rw [this a b (by assumption)]
      right_inv := by
        intro p
        have h : ∀ a : ZMod 2, a + 1 ≠ a := by decide
        simp [h] }
  pair := by
    intro a b h d d' e
    change (d a, d b) = (d' a, d' b) at e
    have cover : ∀ a b x : ZMod 2, a ≠ b → x = a ∨ x = b := by decide
    funext x
    rcases cover a b x h with rfl | rfl
    · exact (Prod.mk.inj e).1
    · exact (Prod.mk.inj e).2

abbrev Digit := Fin 2 → ZMod 2
abbrev Pad (U : Type*) := U → Digit

/-- Product modulo X² + X + 1, with constant coefficient first. -/
def mul (a y : Digit) : Digit :=
  ![a 0 * y 0 + a 1 * y 1, a 0 * y 1 + a 1 * y 0 + a 1 * y 1]

theorem difference_injective (a b : Digit) (h : a ≠ b) :
    Function.Injective (fun y => mul a y + mul b y) := by
  have hfin : ∀ a b y z : Digit, a ≠ b →
      mul a y + mul b y = mul a z + mul b z → y = z := by decide
  exact fun _ _ he => hfin a b _ _ h he

variable {U : Type*}

def line (a : Digit) (y : Pad U) : Pad U := fun j => mul a (y j)

def four (U : Type*) : Layout Digit (Pad U × Pad U) (Pad U) where
  view a :=
    { toFun := fun p => (p.1 + line a p.2, p.2)
      invFun := fun p => (p.1 + line a p.2, p.2)
      left_inv := by intro p; simp [add_assoc, add_self_eq_zero_of_zmod2]
      right_inv := by intro p; simp [add_assoc, add_self_eq_zero_of_zmod2] }
  pair := by
    rintro a b hab ⟨x,y⟩ ⟨x',y'⟩ e
    change (x + line a y, x + line b y) = (x' + line a y', x' + line b y') at e
    obtain ⟨ha,hb⟩ := Prod.mk.inj e
    have he : line a y + line b y = line a y' + line b y' := by
      have h := congrArg₂ (· + ·) ha hb
      rwa [add_add_add_comm, add_self_eq_zero_of_zmod2, zero_add,
        add_add_add_comm x', add_self_eq_zero_of_zmod2, zero_add] at h
    have : y = y' := funext fun i => difference_injective a b hab (congrFun he i)
    subst y'
    exact Prod.ext (add_right_cancel ha) rfl

variable (ℓ : Layout A D P)

/-- The first packet has one public-key shift per group. -/
abbrev Packet (K D : Type*) := K × D

def inner (p : Packet K D) (a : A) : K × P := (p.1, (ℓ.view a p.2).1)

theorem inner_pair {a b : A} (h : a ≠ b) :
    Function.Injective (fun p : Packet K D => (ℓ.inner p a, ℓ.inner p b)) := by
  intro p p' e
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e
  unfold inner at e₁ e₂
  exact Prod.ext (Prod.mk.inj e₁).1
    (ℓ.pair h (Prod.ext (Prod.mk.inj e₁).2 (Prod.mk.inj e₂).2))

variable [AddCommGroup P] [AddCommGroup K]
  (F : A → P → K) (H : A → K → P → P)

def outer (p : Packet K D) (a : A) : P :=
  (ℓ.view a p.2).2 + H a p.1 (ℓ.view a p.2).1

def openKey (p : Packet K D) (a : A) : K :=
  p.1 + F a (ℓ.outer H p a)

def hideKey (a : A) (key : K) (z l : P) : Packet K D :=
  let t := key - F a z
  (t, (ℓ.view a).symm (l, z + H a t l))

theorem open_hide (hp : ∀ x : P, x + x = 0) (a : A) (key : K) (z l : P) :
    ℓ.openKey F H (ℓ.hideKey F H a key z l) a = key := by
  simp [openKey, outer, hideKey, add_assoc, hp, sub_add_cancel]

omit [AddCommGroup K] in
/-- For a fixed packet, an inner answer uniquely specifies its outer address. -/
theorem answer_injective (p : Packet K D) (a : A) :
    Function.Injective (fun v => (ℓ.view a p.2).2 + v) :=
  fun _ _ h => add_left_cancel h

end Layout
end QromOT.BatchOT.Grouped
