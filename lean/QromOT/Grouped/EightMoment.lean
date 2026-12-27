module

public import QromOT.Grouped.SaltedEight
public import QromOT.Grouped.TailMoment

/-! # The marginal cost of a single head and eight rounded tails

Condition on the other public keys, the shared offsets for those keys
and a retained index. For one discarded index the varying input comprises
its key and its own offset. The public fiber contains the head, seven
sibling hints and the retained seed. Restoring the target hint leaves a
comparison of exactly the marginal used by the mask switch.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Cslib.Probability.PMF MaskBridge MarginalCoupling
open scoped Classical BigOperators

abbrev Head := Fin 1024 → Fin 154
abbrev Siblings (H : Type) (a : Digit) := H × ({b : Digit // b ≠ a} → Hint) × Seed

def siblings {H : Type} (a : Digit) (x : Info H) : Siblings H a :=
  (x.1, fun b => x.2.1 b.val, x.2.2)

def insertHint {H : Type} (a : Digit) (x : Siblings H a) (hint : Hint) : Info H :=
  (x.1, fun b => if h : b = a then hint else x.2.1 ⟨b,h⟩, x.2.2)

theorem insert_siblings {H : Type} (a : Digit) (x : Info H) :
    insertHint a (siblings a x) (x.2.1 a) = x := by
  refine Prod.ext rfl (Prod.ext (funext fun b => ?_) rfl)
  by_cases h : b = a <;> simp [insertHint,siblings,h]

set_option exponentiation.threshold 3500 in
theorem image_size (a : Digit) :
    Fintype.card (Siblings Head a × (Hint × Seed)) = 154^1024 * 2^3296 := by
  have hd : Fintype.card Digit = 8 := by simp [Digit]
  have ex : Fintype.card {b : Digit // b ≠ a} = 7 := by
    rw [Fintype.card_subtype_compl (fun b => b = a)]
    simp [hd]
  simp only [Siblings, Head, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ex, Hint, Low, Parity, Seed, Bits, ZMod.card]
  decide

variable {G C M D S : Type} [Fintype S] (order : G → Digit ≃ Option Other)
  (parity : Seed → Parity) (draw : S → Draw D G C Head) (t : Kept D G) (i : G) (j : Other)

def target (s : S) (r : C) := (draw s t.1 i r).2 ((order i).symm (some j))

set_option exponentiation.threshold 3500
set_option synthInstance.maxSize 2400 in
/-- Only tapes with equal side information need the raw collision estimate.
The tape may contain additional rounding coins, which are projected out by main. -/
theorem coordinate (coins : PMF C) (key : PMF S) (main : C → M)
    (side : C → Siblings Head ((order i).symm (some j)))
    (fixed : ∀ s r, siblings ((order i).symm (some j))
      (sample order parity (draw s) t i r).1 = side r)
    (pair : TailMoment.Budget coins key main side
      (fun s x => splitTail parity (target order draw t i j s x))) :
    average key (fun s => GroupLaw.error (coins.map (sample order parity (draw s) t i)) j ^ 2)
      ≤ ((154:ℝ)^1024 * 2^3296) * collisionProbability (coins.map main) := by
  have h := TailMoment.hidden coins key main side
    (fun s x => splitTail parity (target order draw t i j s x))
    (insertHint ((order i).symm (some j)))
    (fun s => coins.map (sample order parity (draw s) t i)) j
  rw [image_size, Nat.cast_mul,Nat.cast_pow,Nat.cast_pow, Nat.cast_ofNat,Nat.cast_ofNat] at h
  apply h
  · intro s
    rw [PMF.map_comp]
    congr 1
    funext r
    apply Prod.ext
    · rw [← fixed s r]
      exact (insert_siblings _ (sample order parity (draw s) t i r).1).symm
    · rfl
  · exact pair

end QromOT.BatchOT.Grouped.Eight
