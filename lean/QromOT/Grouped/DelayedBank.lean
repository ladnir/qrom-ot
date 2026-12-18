module

public import QromOT.Grouped.Delayed
public import QromOT.Grouped.BankWrite
public import QromOT.Grouped.FirstShift

/-! # Query cost of delaying the first-message programming batch -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open PadSwap (Word Init)
open scoped BigOperators Classical

variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid]
  (E : S.Encoding Sid) (sid : Sid)

/-- Resolve target-session addresses only. Other sessions may change
between calls, including when the caller makes a single coherent query. -/
def answerAt (T : S.Table) (rest : Word E.address.width → Word E.width)
    (u : Word E.address.width) : Word E.width :=
  match E.address.dec u with
  | some (i,x) => if i = sid then E.answer x (T x) else rest u
  | none => rest u

theorem global_at (st : State Sid S.Value) :
    E.answerAt sid (localTable sid st) (st.answer E.answer E.address.dec) =
      st.answer E.answer E.address.dec := by
  funext u
  unfold answerAt
  cases h : E.address.dec u with
  | none => rfl
  | some ix =>
    obtain ⟨i,x⟩ := ix
    by_cases hi : i = sid
    · subst i; simp only [↓reduceIte]; exact (State.answer_some E.answer st h).symm
    · simp [hi]

def patch {N : Type} (T : S.Table) (F : N → S.Table) (marks : N → Set S.Address)
    (disj : Pairwise (Function.onFun Disjoint marks))
    (off : ∀ n x, x ∉ marks n → F n x = T x) :
    Delayed.Patch N E.address.width E.width where
  before := E.answerAt sid T
  after n := E.answerAt sid (F n)
  cells n := {u | ∃ x ∈ marks n, E.address.dec u = some (sid,x)}
  unique := by
    intro n m h
    refine Set.disjoint_left.mpr ?_
    rintro u ⟨x,hx,h₁⟩ ⟨y,hy,h₂⟩
    obtain rfl := (Prod.mk.inj (Option.some.inj (h₁.symm.trans h₂))).2
    exact Set.disjoint_left.mp (disj h) hx hy
  off := by
    intro rest n u hu
    unfold answerAt
    cases h : E.address.dec u with
    | none => rfl
    | some ix =>
      obtain ⟨i,x⟩ := ix
      by_cases hi : i = sid
      · subst i
        simp only [off n x (fun hx => hu ⟨x,hx,h⟩)]
      · simp [hi]

variable (D : Translation S) (st : State Sid S.Value) (K : S.Keys)

def firstPatch (k : S.First) (z : S.Masks) : Delayed.Patch P.Pad E.address.width E.width :=
  E.patch sid (localTable sid st)
    (fun n => localTable sid (writeFirst sid st (D.packet n k) (Translation.masks S n z) K))
    (D.marks k z) (D.disjoint k z) (by
      intro n x h
      rw [local_first]
      exact D.off k z _ K _ x h)

variable {W R : Type} [Wires W] [Fintype R] [DecidableEq R]

/-- The two experiments agree from disclosure on. There is one loss for
the entire simultaneous write, regardless of the number of groups. -/
theorem first_delay (k : S.First) (z : S.Masks) (ρ : Init W R)
    (Z : Delayed.Program P.Pad E.address.width E.width W) {Q : ℕ}
    (cost : OracleComp.IsCostBounded (portCost Delayed.charge) Z Q) :
    let p := E.firstPatch sid D st K k z
    |(𝔼 n, (p.run ρ Z n true true).toReal) - (𝔼 n, (p.run ρ Z n false true).toReal)| ≤
      Q * 2 / √(Fintype.card P.Pad) :=
  (E.firstPatch sid D st K k z).bound ρ Z cost

end QromOT.BatchOT.Grouped.Shape.Encoding
