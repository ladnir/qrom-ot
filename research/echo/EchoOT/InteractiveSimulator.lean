module

public import EchoOT.NativeVirtualPrelude
public import EchoOT.NativeExperimentLaw
import all EchoOT.LocalUC

/-! One interactive ideal simulator dispatches on the public static
corruption header. The environment and wrapped adversary retain the
ordinary native clock, mail and oracle interface. -/

public section
namespace EchoOT.Interactive

open LocalUC Cslib.Quantum ProofInterface NativeVirtualCoupling
open scoped Classical

inductive Corruption
  | honest
  | sender
  | receiver
  deriving DecidableEq

def Corruption.parties : Corruption → Finset (Fin 2)
  | .honest => ∅
  | .sender => {0}
  | .receiver => {1}

def Corruption.header (c : Finset (Fin 2)) : Corruption :=
  if 0 ∈ c then .sender else if 1 ∈ c then .receiver else .honest

theorem Corruption.header_parties (c : Corruption) : header c.parties = c := by
  cases c <;> decide

theorem Corruption.parties_header (c : Finset (Fin 2)) (valid : c.card ≤ 1) :
    (header c).parties = c := by
  unfold header
  by_cases left : (0 : Fin 2) ∈ c
  · rw [ite_eq_left left]
    apply Finset.coe_injective
    simpa only [parties, Finset.coe_singleton] using ((Finset.card_le_one_iff_subsingleton.mp valid).eq_singleton_of_mem left).symm
  · by_cases right : (1 : Fin 2) ∈ c
    · rw [ite_eq_right left,ite_eq_left right]
      apply Finset.coe_injective
      simpa only [parties, Finset.coe_singleton] using ((Finset.card_le_one_iff_subsingleton.mp valid).eq_singleton_of_mem right).symm
    · rw [ite_eq_right left,ite_eq_right right]
      apply eq_comm.mp
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i
      fin_cases i <;> assumption

structure Arm (O : Oracle) (i : ℕ) where
  State : Type
  Tape : Type
  finite : Fintype Tape
  draw : PMF Tape
  initial : O.Table i → Tape → State
  endpoint : O.Table i → Tape → Endpoint O i State
  side : O.Table i → Tape → VirtualStepper O i State
  before : O.Table i → Tape → NativeVirtualPrelude.BeforeSide O i State := fun _ _ => .identity

attribute [instance] Arm.finite

variable {O : Oracle} (I : Instance O)

/-- Dispatch happens on the known public role, before any environment
activation. No field reads an environment or adversary residual. -/
structure Simulator where
  arm : (i : ℕ) → Corruption → I.Public i → Arm O i

def Simulator.ofArms (honest sender receiver : (i : ℕ) → I.Public i → Arm O i) : Simulator I where
  arm i
    | .honest => honest i
    | .sender => sender i
    | .receiver => receiver i

variable {I} (S : Simulator I) (i : ℕ) (c : Corruption) (Z A : Controller O)
variable {R : Type} [Fintype R] (v : EuclideanSpace ℂ (Joint Z A i R))

noncomputable def Simulator.atTable (pub : I.Public i) (H : O.Table i) : ℝ :=
  let arm := S.arm i c pub
  average arm.draw fun t =>
    NativeVirtualPrelude.accept Z A (arm.endpoint H t) (arm.side H t) (arm.before H t) (I.publicWord i c.parties pub)
      { endpoint := arm.initial H t, table := H, envLeft := Z.activations.eval i, sideLeft := A.activations.eval i } v

noncomputable def Simulator.score [Fintype (I.Public i)] : ℝ :=
  let _ := O.finite i
  average (I.setup i).eval fun pub =>
    average (O.sample i) (S.atTable i c Z A v pub)

private theorem average_bounds {X : Type} [Fintype X] (d : PMF X) (f : X → ℝ) (bound : ℝ)
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ bound) : 0 ≤ average d f ∧ average d f ≤ bound :=
  ⟨NativeExperimentLaw.nonnegative d (fun x => (h x).1),
    (average_mono d (fun x => (h x).2)).trans_eq (average_const d bound)⟩

theorem Simulator.score_probability [Fintype (I.Public i)] (unit : ‖v‖ = 1) :
    0 ≤ S.score i c Z A v ∧ S.score i c Z A v ≤ 1 := by
  let _ := O.finite i
  unfold Simulator.score Simulator.atTable
  apply average_bounds
  intro pub
  apply average_bounds
  intro H
  apply average_bounds
  intro t
  simpa only [unit, one_pow] using
    (NativeVirtualPrelude.bounds Z A _ _ _ (I.publicWord i c.parties pub) _ v)

end EchoOT.Interactive
