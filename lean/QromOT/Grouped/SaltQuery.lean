module

public import QromOT.Grouped.PadComparison

/-! # Removing earlier superposition queries to one salt slice -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.SaltQuery
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open PadSwap Finset
open scoped BigOperators

variable {a b : ℕ} {N X Y W R Ω : Type} [DecidableEq N]
  (dec : Word a → Option (N × X)) (enc : N → X → Y → Word b)
  (T : N → X → Y) (v : X → Y)
  [Fintype N] [Wires W] [Fintype R] [DecidableEq R]

def region (n : N) : Set (Word a) := {x | ∃ i, dec x = some (n,i)}

theorem energy (rest : Query a b) :
    SumSqBound (fun n =>
      (xorGate (answer dec enc (Function.update T n v) rest) :
        Matrix (Word (a+b)) (Word (a+b)) ℂ) -
      (xorGate (answer dec enc T rest) : Matrix (Word (a+b)) (Word (a+b)) ℂ)) 2 := by
  apply sum_norm_sq_xorGate_sub_le _ _ (region dec)
  · intro n m h
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨i,hi⟩ ⟨j,hj⟩
    exact h (Prod.mk.inj (Option.some.inj (hi.symm.trans hj))).1
  intro n x hx
  unfold answer
  cases h : dec x with
  | none => rfl
  | some p =>
    obtain ⟨m,i⟩ := p
    have e : m ≠ n := fun e => hx ⟨i,by rwa [← e]⟩
    simp only [Function.update_of_ne e]

def related (A B : N → N → X → Y) :=
  A = (fun n => Function.update T n v) ∧ B = (fun _ => T)

theorem coupled :
    (machine dec enc T).HandlerCoupled 2 (related T v) (fun _ => 1) := by
  rintro rest A B ⟨rfl,rfl⟩
  exact .query (q := 0) Function.Embedding.inr _ _ _ _ (energy dec enc T v rest)
    (.ret _ _ (Or.inl ⟨⟨(),fun _ => ⟨rfl,rfl⟩⟩,rfl,rfl⟩))

abbrev Closed (W : Type) := ProbOracleComp (ClosedPorts (W ⊕ Empty))

def initial (pre : Prog a b W Ω) : Closed W Ω :=
  Prod.fst <$> ((machine dec enc T).host W).runFrom pre T

def score (ρ : Init W R) (Y : Closed W Bool) : ℝ :=
  (((ProbOracleComp.runWith (closedHandler (W ⊕ Empty)) Y ρ).map Prod.fst) true).toReal

/-- Both continuations may depend on the salt, the full original table, and
the classical output. All of the caller's quantum memory is passed through. -/
theorem blank [Nonempty N] (ρ : Init W R) (pre : Prog a b W Ω)
    (cont : N → Ω → Closed W Bool) {Q : ℕ}
    (cost : OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) pre Q) :
    |(𝔼 n, score ρ (initial dec enc (Function.update T n v) pre >>= cont n)) -
      (𝔼 n, score ρ (initial dec enc T pre >>= cont n))| ≤ Q * 2 / √(Fintype.card N) := by
  have hc := QMachine.gatesCoupled_runFrom (coupled dec enc T v) cost
    (sA := fun n => Function.update T n v) (sB := fun _ => T) ⟨rfl,rfl⟩
  have hm := hc.map (P' := Eq) Prod.fst (by
    rintro u w (⟨⟨x,hx⟩,_⟩ | rfl)
    · exact funext fun n => (hx n).1.trans (hx n).2.symm
    · rfl) (fun _ => rfl)
  have hb := hm.bind (P' := Eq) (q₂ := 0) (g := cont)
    (by rintro u _ rfl; exact .done (fun _ => rfl) (fun _ => rfl)) (fun _ => rfl)
  have hd := (hb.toGatesDifferUntil R (fun _ _ h => h)).abs_mean_le
    (by norm_num) {true} ρ
  simp only [PMF.toOuterMeasure_apply_singleton, sub_div, ← Fintype.expect_eq_sum_div_card,
    Nat.add_zero] at hd
  exact hd

end QromOT.BatchOT.Grouped.SaltQuery
