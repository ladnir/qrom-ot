import QromOT.Grouped.EightCheckIdeal

/-! # The programmed table becomes visible on the first real delivery -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000
variable {S : Suite}

namespace Checkpoint
variable (T U : S.Book) (t : SenderGame.Tape S) {Sid : Type} [DecidableEq Sid] (sid : Sid)
  (g : State Sid S.Value)

def scene : Trace S → S.Book
  | .inl m => if m.started then U else T
  | .inr _ => U

def liftBefore : ((Option S.Message × Before S) ⊕ Request S) → Trace S
  | .inl y => .inl y.2
  | .inr a => .inr (enter a)

def Good (b : IdealState S) (code : Sim.Code S (SenderGame.Result S))
    (a : (Option S.Message × Before S) ⊕ Request S) : Prop :=
  let v := resolveIdeal U t a
  ∃ g', Sim.Executes sid {0} (b,g) code v.1 (v.2,g') ∧
    localTable sid g' = scene T U (liftBefore a) ∧ ForeignEq sid g' g

theorem push_ideal (hu : U = program t.k t.z T (SenderGame.publicAt T t.K))
    (start : Bool) (m : Before S) (ht : localTable sid g = scene T U (.inl m)) :
    Good T U t sid g (beforeOT m) (SenderGame.tick start (beforeIdeal t m))
      (push t.k start m) := by
  rcases m with ⟨_|_,c,v⟩
  · change localTable sid g = T at ht
    cases start
    · exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
    · let m := beforeIdeal t ⟨false,c,v⟩
      have hp := SenderGame.launch sid g m {choice := c} rfl
      dsimp only [m,beforeIdeal] at hp
      let g' := SenderGame.writeFirst sid g t.k t.z (SenderGame.publicAt (localTable sid g) t.K)
      have hg : localTable sid g' = U := by
        unfold g'
        rw [SenderGame.local_first,ht,hu]
      refine ⟨g',?_,hg,(ForeignEq.refl sid g).private_write _⟩
      exact hp
  · change localTable sid g = U at ht
    cases v with
    | none => cases c <;> exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
    | some v =>
      cases v with
      | response R =>
        cases c with
        | none =>
          exact ⟨g,SenderGame.defer sid g (beforeIdeal t ⟨true,none,some (.response R)⟩)
            R,ht,ForeignEq.refl _ _⟩
        | some σ => exact ⟨g,inspect U t sid g R σ start ht,ht,ForeignEq.refl _ _⟩
      | _ => cases c <;> exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩

theorem net_ideal (hu : U = program t.k t.z T (SenderGame.publicAt T t.K))
    (q : S.Schedule) (m : Before S) (ht : localTable sid g = scene T U (.inl m)) :
    Good T U t sid g (beforeOT m) (SenderGame.step q (beforeIdeal t m))
      (beforeNet t.k q m) := by
  cases q with
  | read i => fin_cases i <;> exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
  | deliver i =>
    fin_cases i
    · exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
    · exact push_ideal T U t sid g hu true m ht
  | inject i msg =>
    fin_cases i
    · exact push_ideal T U t sid g hu false {m with inbox := some msg} ht
    · exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩

theorem net_after (q : S.Schedule) (m : After S) (ht : localTable sid g = U) :
    let y := afterNet t.k (idealRule U t m.req) q m
    Sim.Executes sid {0} (afterOT U t m,g) (SenderGame.step q (afterIdeal U t m))
      (y.1,afterIdeal U t y.2) (afterOT U t y.2,g) := by
  cases q with
  | read i => fin_cases i <;> exact Sim.done _
  | deliver i =>
    fin_cases i
    · exact Sim.done _
    · exact advance_ideal U t sid g m true ht
  | inject i msg =>
    fin_cases i
    · exact advance_ideal U t sid g {m with inbox := some msg} false ht
    · exact Sim.done _

end Checkpoint
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
