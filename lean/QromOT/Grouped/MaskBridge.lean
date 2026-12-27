module

public import QromOT.Grouped.GroupLaw
public import QromOT.Grouped.MaskTranslation
public import QromOT.Common.Basic

/-!
# Switching the difference in the fresh-domain receiver comparison

The retained branch in each group is denoted by `none`. The other branches
have one pad address each. After the first message the caller sees the
public observation, all masks, and can use all slot labels. A change from
the sender's difference to the predicted tweak is invisible on detached
pads. On actual pads each endpoint pays the joint marginal comparison once.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.MaskBridge
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open PadSwap MaskTranslation GroupLaw Finset
open scoped BigOperators Classical

variable {G A U I L K D X W R : Type} {a b : ℕ}
  [Zero A] [AddCommGroup L] [Module (ZMod 2) L]
  (bits : A → I → ZMod 2) (order : G → A ≃ Option U)

def kept (i : G) := (order i).symm none

def combine (fixed : G → I → L) (v : G × U → I → L) (i : G) (a : A) : I → L :=
  match order i a with
  | none => fixed i
  | some u => v (i,u)

def move (δ : L) : Equiv.Perm (G × U → I → L) :=
  Equiv.addRight (fun p j =>
    (bits ((order p.1).symm (some p.2)) j + bits (kept order p.1) j) • δ)

omit [Zero A] in
theorem combine_move (δ : L) (fixed : G → I → L) (v : G × U → I → L) :
    combine order fixed (move bits order δ v) =
      translate bits (kept order) δ (combine order fixed v) := by
  funext i a j
  obtain ⟨u,rfl⟩ := (order i).symm.surjective a
  cases u with
  | none => simp [combine, MaskTranslation.translate, kept, zmod2_add_self]
  | some u => simp [combine, MaskTranslation.translate, move]

variable [Fintype G] [Fintype I] [Fintype L] [Fintype U]
  (π : L →ₗ[ZMod 2] ZMod 2) (hzero : bits 0 = 0)

abbrev Test (G A I L : Type) (a b : ℕ) (W : Type) :=
  (G → A → I → L) → ((G × I → ZMod 2) → ZMod 2 → L) → Prog a b W Bool

/-- The binary checks and output masks use the true odd difference on both
sides. Only the difference inside the transmitted masks is switched. -/
def caller (fixed w : G → I → L) (δ d : L) (Z : Test G A I L a b W)
    (v : G × U → I → L) : Prog a b W Bool :=
  let pads := combine order fixed v
  Z (masks bits w pads d) (slots π w pads δ)

include hzero in
omit [Fintype L] [Fintype U] in
theorem caller_move (fixed w : G → I → L) (Δ Γ : L) (odd : π (Δ + Γ) = 1)
    (Z : Test G A I L a b W) (v : G × U → I → L) :
    caller bits order π fixed w (Δ + Γ) Γ Z (move bits order (Δ + Γ) v) =
      caller bits order π fixed w (Δ + Γ) Δ Z v := by
  dsimp only [caller]
  rw [combine_move, translate_masks bits hzero, translate_slots bits hzero _ π _ _ odd]

variable [Fintype K] [Nonempty K] [Fintype D] [Fintype X]
  [Wires W] [Fintype R] [DecidableEq R]
  (decode : Word a → Option ((G × U) × K)) (enc : G × U → K → (I → L) → Word b)

abbrev View (D G X : Type) := D × (G → X)

def actual (d : PMF D) (p : D → G → Sample X U K)
    (ρ : View D G X → Init W R) (Z : View D G X → (G × U → I → L) → Prog a b W Bool) : ℝ :=
  average (batch d p) (fun z => 𝔼 t : FreshPad.Coins (G × U) K (I → L),
    (run decode enc (ρ z.1) t.1 (Z z.1 (FreshPad.read z.2 t.1)) true).toReal)

def detached (d : PMF D) (p : D → G → Sample X U K)
    (ρ : View D G X → Init W R) (Z : View D G X → (G × U → I → L) → Prog a b W Bool) : ℝ :=
  average ((batch d p).map Prod.fst) (fun x => 𝔼 t : FreshPad.Coins (G × U) K (I → L),
    (run decode enc (ρ x) t.1 (Z x t.2) true).toReal)

variable (d : PMF D) (p : D → G → Sample X U K)
    (ρ : View D G X → Init W R) (fixed w : View D G X → G → I → L)
    (Δ Γ : View D G X → L) (odd : ∀ x, π (Δ x + Γ x) = 1)
    (Z : View D G X → Test G A I L a b W)

def side (c : View D G X → L) (x : View D G X) :=
  caller bits order π (fixed x) (w x) (Δ x + Γ x) (c x) (Z x)

include hzero odd in
omit [Nonempty K] in
theorem same :
    detached decode enc d p ρ (side bits order π fixed w Δ Γ Z Δ) =
    detached decode enc d p ρ (side bits order π fixed w Δ Γ Z Γ) := by
  apply congrArg (average _)
  funext x
  let e := Equiv.prodCongr (Equiv.refl (G × U → K → I → L)) (move bits order (Δ x + Γ x))
  refine Fintype.expect_equiv e _ _ fun t => ?_
  change _ = (run decode enc (ρ x) t.1
    (side bits order π fixed w Δ Γ Z Γ x (move bits order (Δ x + Γ x) t.2)) true).toReal
  unfold side
  rw [caller_move bits order π hzero _ _ _ _ (odd x)]

include hzero odd in
/-- One adaptive caller for the two endpoints. Its query bound only
limits calls to the pad oracle. No bound on local work is inferred. -/
theorem switch_difference {Q : ℕ}
    (hq : ∀ x masks slots, OracleComp.IsCostBounded
      (portCost (fun _ : Query a b => 1)) (Z x masks slots) Q) :
    |actual decode enc d p ρ (side bits order π fixed w Δ Γ Z Δ) -
      actual decode enc d p ρ (side bits order π fixed w Δ Γ Z Γ)| ≤
      2 * ((∑ i, ∑ j, average d (fun t => error (p t i) j)) +
        Q * 2 / √(Fintype.card K)) := by
  have h (c : View D G X → L) := GroupLaw.detach d p decode enc ρ
    (side bits order π fixed w Δ Γ Z c) (Q := Q) (fun x _ => hq x _ _)
  have hm := same bits order π hzero decode enc d p ρ fixed w Δ Γ odd Z
  rw [two_mul]
  refine (abs_sub_le _ (detached decode enc d p ρ (side bits order π fixed w Δ Γ Z Δ)) _).trans
    (add_le_add (h Δ) ?_)
  rw [hm, abs_sub_comm]
  exact h Γ

end QromOT.BatchOT.Grouped.MaskBridge
