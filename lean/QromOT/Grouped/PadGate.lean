module

public import QromOT.Grouped.PadSwap
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling
public import CslibFrontier.Computability.QueryComplexity.Quantum.XorOracle

/-!
# A quantum comparison for the simultaneous seed-pad replacement

The caller can supply arbitrary answers outside the target's pad domains
on each query. This includes other sessions and a programmed packet digest.
The secret shift is never supplied to the caller.
-/

@[expose] public noncomputable section

namespace QromOT.BatchOT.Grouped.PadSwap

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open scoped BigOperators

abbrev Word (k : ℕ) := Fin k → Bool

variable {a b : ℕ} {J L Y : Type} [AddCommGroup L] [DecidableEq L] [Fintype L]
  (decode : Word a → Option (J × L)) (enc : J → L → Y → Word b)

/-- Only the designated session's pad cells return a value from T. -/
def answer (T : J → L → Y) (rest : Word a → Word b) (x : Word a) : Word b :=
  match decode x with
  | none => rest x
  | some (j,z) => enc j z (T j z)

def marked (r : J → L) (n : Shift L) : Set (Word a) :=
  {x | ∃ j, decode x = some (j,r j + n.val)}

omit [Fintype L] [DecidableEq L] in
theorem disjoint (r : J → L) : Pairwise (Function.onFun Disjoint (marked decode r)) := by
  intro n n' hn
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨j,h⟩ ⟨j',h'⟩
  obtain ⟨rfl,he⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans h'))
  exact hn (unique_shift (r := r) (j := j) rfl he)

theorem energy (x : Source J L Y) (rest : Word a → Word b) :
    SumSqBound (fun n : Shift L =>
      (xorGate (answer decode enc (swap n x).2.1 rest) :
        Matrix (Word (a+b)) (Word (a+b)) ℂ) -
      (xorGate (answer decode enc x.2.1 rest) : Matrix (Word (a+b)) (Word (a+b)) ℂ)) 2 := by
  apply sum_norm_sq_xorGate_sub_le _ _ (marked decode x.1) (disjoint decode x.1)
  intro n u hn
  unfold answer
  cases he : decode u with
  | none => rfl
  | some p =>
    obtain ⟨j,z⟩ := p
    have hz : z ≠ x.1 j + n.val := fun e => hn ⟨j,by rwa [← e]⟩
    simp [swap,overlay,hz]

abbrev Query (a b : ℕ) := Word a → Word b
abbrev WiresFor (a b : ℕ) (_ : Query a b) := Fin (a+b)
abbrev ReplyFor (a b : ℕ) (_ : Query a b) := Unit

def machine (init : J → L → Y) : QMachine Empty (fun _ : Empty => Empty)
    OracleSpec.empty (WiresFor a b) (ReplyFor a b) where
  State := J → L → Y
  init := pure init
  handle rest T := do
    let _ ← ProbOracleComp.query (.inl ⟨a+b,Function.Embedding.inr,
      .unitary (xorGate (answer decode enc T rest))⟩)
    return ((),T)

def Related (s t : Shift L → J → L → Y) : Prop :=
  ∃ x : Source J L Y, s = (fun n => (swap n x).2.1) ∧ t = (fun _ => x.2.1)

theorem coupled (init : J → L → Y) :
    (machine decode enc init).HandlerCoupled 2 Related (fun _ => 1) := by
  intro rest A B h
  obtain ⟨x,rfl,rfl⟩ := h
  exact .query (q := 0) Function.Embedding.inr _ _ _ _ (energy decode enc x rest)
    (.ret _ _ (Or.inl ⟨⟨(),fun _ => ⟨rfl,rfl⟩⟩,x,rfl,rfl⟩))

end QromOT.BatchOT.Grouped.PadSwap
