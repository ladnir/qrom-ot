module

public import QromOT.Grouped.PadRun

/-! # Comparing an early write with a write at the first disclosure

The caller can make arbitrary coherent queries. It can disclose the hidden
index at any time, at which point both executions use the same table.
No outside-session table or private advice has to be discarded.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Delayed

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open PadSwap (Word Init)
open Finset
open scoped BigOperators

variable {a b : ℕ} {N W R : Type} [Wires W] [Fintype R] [DecidableEq R]

abbrev Query (a b : ℕ) := Option (Word a → Word b)
abbrev Lend (a b : ℕ) : Query a b → Type
  | some _ => Fin (a+b)
  | none => Empty
abbrev Reply (N : Type) : Query a b → Type
  | some _ => Unit
  | none => N

def charge : Query a b → ℕ
  | some _ => 1
  | none => 0

/-- A caller supplies the answers for addresses outside the target namespace. -/
structure Patch (N : Type) (a b : ℕ) where
  before : (Word a → Word b) → Word a → Word b
  after : N → (Word a → Word b) → Word a → Word b
  cells : N → Set (Word a)
  unique : Pairwise (Function.onFun Disjoint cells)
  off : ∀ r n x, x ∉ cells n → after n r x = before r x

variable (p : Patch N a b)

def Patch.oracle (init : N) : QMachine Empty (fun _ : Empty => Empty)
    OracleSpec.empty (Lend a b) (Reply (a := a) (b := b) N) where
  State := N × Bool
  init := pure (init,false)
  handle
    | none => fun s => pure (s.1,(s.1,true))
    | some rest => fun s => do
      let f := if s.2 then p.after s.1 rest else p.before rest
      let _ ← ProbOracleComp.query (.inl ⟨a+b,Function.Embedding.inr,
        .unitary (xorGate f)⟩)
      return ((),s)

def paired (A B : N → N × Bool) := A = (fun n => (n,true)) ∧ B = (fun n => (n,false))

variable [Fintype N]

theorem Patch.coupled (init : N) :
    (p.oracle init).HandlerCoupled 2 paired charge := by
  rintro (_ | rest) A B ⟨rfl,rfl⟩
  · exact .ret _ _ (Or.inr rfl)
  · have h : SumSqBound (fun n =>
        (xorGate (p.after n rest) : Matrix (Word (a+b)) (Word (a+b)) ℂ) -
        (xorGate (p.before rest) : Matrix (Word (a+b)) (Word (a+b)) ℂ)) 2 :=
      sum_norm_sq_xorGate_sub_le _ _ p.cells p.unique (p.off rest)
    exact .query (q := 0) Function.Embedding.inr _ _ _ _ h
      (.ret _ _ (Or.inl ⟨⟨(),fun _ => ⟨rfl,rfl⟩⟩,rfl,rfl⟩))

abbrev Program (N : Type) (a b : ℕ) (W : Type) :=
  ProbOracleComp (QPorts W (Lend a b) (Reply (a := a) (b := b) N)) Bool

variable (ρ : Init W R) (Z : Program N a b W)

def Patch.run (n : N) (early : Bool) :=
  (ProbOracleComp.runWith (closedHandler (W ⊕ Empty))
    (Prod.fst <$> ((p.oracle n).host W).runFrom Z (n,early)) ρ).map Prod.fst

theorem Patch.bound [Nonempty N] {Q : ℕ}
    (cost : OracleComp.IsCostBounded (portCost charge) Z Q) :
    |(𝔼 n, (p.run ρ Z n true true).toReal) - (𝔼 n, (p.run ρ Z n false true).toReal)| ≤
      Q * 2 / √(Fintype.card N) := by
  let i : N := Classical.ofNonempty
  have h := QMachine.gatesDifferUntil_runFrom R (p.coupled i)
    Z cost (sA := fun n => (n,true)) (sB := fun n => (n,false)) ⟨rfl,rfl⟩
  have hd := h.abs_mean_le (by norm_num) {true} ρ
  simp only [PMF.toOuterMeasure_apply_singleton, sub_div, ← Fintype.expect_eq_sum_div_card] at hd
  exact hd

end QromOT.BatchOT.Grouped.Delayed
