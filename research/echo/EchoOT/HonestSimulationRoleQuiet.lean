module

public import EchoOT.HonestSimulationRolePublic
import all EchoOT.LocalUC

/-!
# Contract for an unobserved native role pulse

Internal pulses execute the actual side controller. If its classical port
word is fixed on the protected branch, the native acceptance recursion
collapses to the one retained residual and the exact physical cursor.
-/

public section

namespace EchoOT.HonestSimulation.Role

open LocalUC Finset
open scoped BigOperators

variable {O : Oracle} {n : ℕ} {R T : Type} [Fintype R]
variable (Z S : Controller O) (M : Endpoint O n T) (pub : Word)

abbrev World := EuclideanSpace ℂ (Joint Z S n R)

structure Quiet (s : Cursor O n T) (ψ : World Z S (R := R) (n := n)) where
  side : s.next = .side
  charge : s.sideLeft ≠ 0
  outcome : S.Outcome n (S.read n (frame pub s.mail))
  silent : ∀ o ≠ outcome, sideBranch Z S (S.read n (frame pub s.mail)) s.table o ψ = 0

abbrev Quiet.cursor {s : Cursor O n T} {ψ : World Z S (R := R) (n := n)}
    (pulse : Quiet Z S pub s ψ) : Cursor O n T :=
  sideStep M s (SideAction.decode (List.ofFn pulse.outcome))

noncomputable def Quiet.state {s : Cursor O n T} {ψ : World Z S (R := R) (n := n)}
    (pulse : Quiet Z S pub s ψ) : World Z S (R := R) (n := n) :=
  sideBranch Z S (S.read n (frame pub s.mail)) s.table pulse.outcome ψ

private theorem accept_zero (s : Cursor O n T) :
    accept Z S M pub s (0 : World Z S (R := R) (n := n)) = 0 := by
  have bound := accept_bounds Z S M pub s (0 : World Z S (R := R) (n := n))
  apply le_antisymm _ bound.1
  simpa using bound.2

/-- Apply the ordinary native acceptance equations to a local hidden pulse.
No virtual-clock or ideal-state equality is assumed here. -/
theorem Quiet.accept_eq {s : Cursor O n T} {ψ : World Z S (R := R) (n := n)}
    (pulse : Quiet Z S pub s ψ) :
    accept Z S M pub s ψ = accept Z S M pub (Quiet.cursor Z S M pub pulse) (Quiet.state Z S pub pulse) := by
  rw [accept_side Z S M pub s ψ pulse.side, ite_eq_right pulse.charge]
  dsimp only
  classical
  rw [sum_eq_single pulse.outcome]
  · rfl
  · intro o _ different
    rw [pulse.silent o different, accept_zero]
  · simp

/-- Chain physical hidden operations while retaining the full outside advice.
A later pulse receives the actual post-pulse cursor and its residual. -/
inductive QuietChain : Cursor O n T → World Z S (R := R) (n := n) →
    Cursor O n T → World Z S (R := R) (n := n) → Type
  | done (s : Cursor O n T) (ψ : World Z S (R := R) (n := n)) : QuietChain s ψ s ψ
  | before {s t : Cursor O n T} {ψ χ : World Z S (R := R) (n := n)} (p : Quiet Z S pub s ψ)
      (tail : QuietChain (Quiet.cursor Z S M pub p) (Quiet.state Z S pub p) t χ) :
      QuietChain s ψ t χ

theorem QuietChain.accept_eq {s t : Cursor O n T} {ψ χ : World Z S (R := R) (n := n)}
    (chain : QuietChain Z S M pub s ψ t χ) :
    accept Z S M pub s ψ = accept Z S M pub t χ := by
  induction chain with
  | done => rfl
  | before p tail ih => exact (Quiet.accept_eq Z S M pub p).trans ih

end EchoOT.HonestSimulation.Role
