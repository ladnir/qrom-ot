import EchoOT.BatchOT.Global.NativeEval

/-! # Oracle queries and weighted device work for a routed public query -/
noncomputable section
namespace EchoOT.BatchOT.Global.RoutingCosts

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq NativeSequence NativeEval

variable {P : Params} {W : Type}

/-- An external implementation cost for each placed device instruction. -/
def deviceCost (time : QOp W → ℕ) :
    ℕ ⊕ (QOp W ⊕ (Σ _ : Empty, Empty ↪ W)) → ℕ
  | .inr (.inl op) => time op
  | _ => 0

def timeBound (time : QOp W → ℕ) : List (NativeSequence.Unitary W) → ℕ
  | [] => 0
  | u :: us => time u.op + timeBound time us

open OracleComp in
private theorem execute_time {α : Type} (r : α) (time : QOp W → ℕ)
    (us : List (NativeSequence.Unitary W)) :
    IsCostBounded (deviceCost time) (execute r us) (timeBound time us) := by
  induction us with
  | nil => exact .pure _ 0
  | cons u us ih =>
    unfold execute timeBound device
    exact (IsCostBounded.query _).bind fun _ => ih

/-- Four native FS imports per public query. -/
theorem target_queries (R : Routing P W) :
    OracleComp.IsCostBounded hashCost (run R order) 4 :=
  run_hashCalls R order

private def portOf : FS.Query P → Option HashPort
  | .main => some .main
  | .bind => some .bind
  | .first => some .first
  | .challenge => some .challenge
  | _ => none

/-- Charge only calls to one chosen native port. -/
def portCost (t : HashPort) : ℕ ⊕ (QOp W ⊕ (Σ q : FS.Query P, FS.lend P q ↪ W)) → ℕ
  | .inr (.inr ⟨q, _⟩) => if portOf q = some t then 1 else 0
  | _ => 0

open OracleComp in
private theorem selectedQueries (R : Routing P W) (t : HashPort) (hs : List HashPort) :
    IsCostBounded (portCost t) (run R hs) (hs.count t) := by
  induction hs with
  | nil => exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
  | cons h hs ih =>
    have eq : (h :: hs).count t =
        0 + (portCost t (W := W) (.inr (.inr ⟨h.command P, R.lend h⟩)) + (0 + (hs.count t + 0))) := by
      cases h <;> cases t <;> simp [portCost, portOf, HashPort.command, Nat.add_comm]
    rw [eq]
    unfold NativeSequence.run device
    exact (IsCostBounded.query _).bind fun _ => (IsCostBounded.query _).bind fun _ =>
      (IsCostBounded.query _).bind fun _ => ih.bind fun _ => .pure _ 0

/-- Each of the four native ports receives one call, including on an input
supported entirely on a different SID. -/
theorem queries_per_port (R : Routing P W) (t : HashPort) :
    OracleComp.IsCostBounded (portCost t) (run R order) 1 := by
  have e : order.count t = 1 := by cases t <;> decide
  simpa only [e] using selectedQueries R t order

/-- The thirteen device operations in the closed implementation carry their
individual weights. In particular the foreign evaluator has its own cost.
Only device work is charged by this statement. -/
theorem weighted_device_work (R : Routing P W) (st : FS.State P) (time : QOp W → ℕ) :
    OracleComp.IsCostBounded (deviceCost time) (resolved R st order)
      (timeBound time (gates R st order)) := by
  rw [resolved_eq_execute]
  exact execute_time _ _ _

/-- The same device budget after dispatch through the actual FS network. Pure
classical returns carry zero weight in this cost model. -/
theorem real_device_work (R : Routing P W) (C : Finset (Fin 2))
    (initial : ProbComp (FS.State P)) (st : FS.State P) (time : QOp W → ℕ) :
    OracleComp.IsCostBounded (deviceCost time)
      ((realMachine C initial).runFrom (run R order) st)
      (timeBound time (gates R st order)) := by
  rw [run_protocol, ← Nat.add_zero (timeBound time (gates R st order))]
  exact (weighted_device_work R st time).bind fun _ => .pure _ 0

end EchoOT.BatchOT.Global.RoutingCosts
