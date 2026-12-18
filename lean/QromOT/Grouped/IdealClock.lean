import QromOT.Grouped.CheckIdeal

/-! # The programmed table becomes visible on the first real delivery -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Checkpoint
variable (T U : S.Table) (t : Sim.Tape S) {Sid : Type} [DecidableEq Sid] (sid : Sid)
  (g : State Sid S.Value) [LocalCodec S.codec]

def scene : Trace S → S.Table
  | .inl m => if m.started then U else T
  | .inr _ => U

def liftBefore : ((Option S.Message × Before S) ⊕ Request S) → Trace S
  | .inl y => .inl y.2
  | .inr a => .inr (enter a)

def Good (b : BatchState P) (code : Sim.Code S (Sim.Result S))
    (a : (Option S.Message × Before S) ⊕ Request S) : Prop :=
  let v := resolveIdeal U t a
  ∃ g', Sim.Executes sid {0} (b,g) code v.1 (v.2,g') ∧
    localTable sid g' = scene T U (liftBefore a) ∧ ForeignEq sid g' g

theorem push_ideal (hu : U = patched T t.k t.z t.keys)
    (start : Bool) (m : Before S) (ht : localTable sid g = scene T U (.inl m)) :
    Good T U t sid g (beforeOT m) (Sim.sender start (beforeIdeal U t m))
      (push t.k start m) := by
  rcases m with ⟨_|_,c,v⟩
  · change localTable sid g = T at ht
    cases start
    · exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
    · let m := beforeIdeal U t ⟨false,c,v⟩
      have hp := Sim.sender_program sid g m {receiverChoice := c} rfl
      dsimp only [m,beforeIdeal] at hp
      let g' := writeFirst sid g t.k t.z (publicKeys (localTable sid g) t.keys)
      have hg : localTable sid g' = U := by
        unfold g'
        rw [local_first,ht,hu]
        rfl
      refine ⟨g',?_,hg,(ForeignEq.refl sid g).private_write _⟩
      have hd : localTable sid g' ⟨.first,t.k⟩ = U ⟨.first,t.k⟩ := congrFun hg _
      change Sim.Executes sid {0} ({receiverChoice := c},g) (Sim.sender true m) (some (Message.keys t.k),
        {m with stage := .check (U ⟨.first,t.k⟩),fromReceiver := some (.keys t.k)}) ({receiverChoice := c},g')
      erw [← hd]
      exact hp
  · change localTable sid g = U at ht
    cases v with
    | none => cases c <;> exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩
    | some v =>
      cases v with
      | response R =>
        cases c with
        | none =>
          exact ⟨g,Sim.sender_defer sid g (beforeIdeal U t ⟨true,none,some (.response R)⟩)
            start _ R rfl rfl,ht,ForeignEq.refl _ _⟩
        | some σ => exact ⟨g,inspect U t sid g R σ start ht,ht,ForeignEq.refl _ _⟩
      | _ => cases c <;> exact ⟨g,Sim.done _,ht,ForeignEq.refl _ _⟩

theorem net_ideal (hu : U = patched T t.k t.z t.keys)
    (q : S.Schedule) (m : Before S) (ht : localTable sid g = scene T U (.inl m)) :
    Good T U t sid g (beforeOT m) (Sim.single {0} q (beforeIdeal U t m))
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
    Sim.Executes sid {0} (afterOT U t m,g) (Sim.single {0} q (afterIdeal U t m))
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
end QromOT.BatchOT.Grouped.Shape.Encoding
