import QromOT.Grouped.Transcript
import QromOT.Grouped.FirstGame

/-! # Transcripts of the native real execution with a corrupt receiver -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
variable (T : S.Table) (s : S.Sender) (r : S.Receiver)

def pairs : Stage S → Option P.Pairs
  | .initial p | .replied _ p => p
  | .finished _ M _ => some M

def toReal (x : Log S) : S.Memory :=
  {r,s,pairs := pairs x.stage,fromReceiver := x.inbox,fromSender := outbox (actual T s) x.stage
   delta := match x.stage with
     | .initial _ => none
     | .replied k _ | .finished k _ _ => some (respond T s k).2
   sent := match x.stage with | .finished .. => true | _ => false}

theorem tick_real (x : Log S) :
    senderAt T (toReal T s r x) =
      let y := tick (actual T s) x
      (y.1,toReal T s r y.2) := by
  rcases x with ⟨a,_|v⟩
  · cases a with
    | replied k p => cases p <;> rfl
    | _ => rfl
  · cases a with
    | initial p => cases v <;> rfl
    | replied k p => cases v <;> cases p <;> rfl
    | finished => cases v <;> rfl

theorem net_real (x : Log S) (q : S.Schedule) :
    networkAt T {1} q (toReal T s r x) =
      let y := network (actual T s) q x
      (y.1,toReal T s r y.2) := by
  cases q with
  | read i => fin_cases i <;> rfl
  | inject i v =>
    fin_cases i
    · rfl
    · exact tick_real T s r {x with inbox := some v}
  | deliver i =>
    fin_cases i
    · exact tick_real T s r x
    · rfl

variable {Sid W Ref : Type} [DecidableEq Sid] (sid : Sid)

theorem implements_real :
    Implements sid {1} (plainReal sid {1} S) (fun _ => T) (action (actual T s))
      (fun x m => m.1 = toReal T s r x ∧ localTable sid m.2 = T) := by
  constructor
  · exact fun _ _ h => h.2
  · rintro i x ⟨m,g⟩ ⟨rfl,hg⟩
    refine ⟨(toReal T s r (action (actual T s) i x).2,g),?_,⟨rfl,hg⟩,ForeignEq.refl _ _⟩
    rcases i with ⟨j,u⟩|⟨_,_⟩|q
    · fin_cases j
      · cases u <;> try rfl
        rcases x with ⟨a,v⟩
        cases a with
        | initial p => cases p <;> rfl
        | replied k p => cases p <;> rfl
        | finished => rfl
      · rfl
    · rfl
    · dsimp only [plainReal,action]
      rw [hg,net_real]
  · rintro c w x ⟨m,g⟩ ⟨hm,hg⟩ hc
    exact ⟨⟨hm,(preserved sid {1} g c hc w).trans hg⟩,rfl⟩

variable [Wires W] [Fintype Ref] [DecidableEq Ref]
  (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

theorem real_law (ok : E.allowed sid {1} Y) (B : Base S Sid) (V : S.Table) :
    E.play (plainReal sid {1} S) (PMF.pure ({r,s},fresh sid B T)) Y ρ =
      closed (E.compile sid (fun _ => T) (action (actual T s)) Y {} (fresh sid B V)) ρ := by
  unfold play
  rw [PMF.pure_bind]
  exact (implements_real T s r sid).law E Y ok {} _ ⟨rfl,local_fresh _ _ _⟩ _
    (foreign_fresh _ _ _ _) ρ

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
