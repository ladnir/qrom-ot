import QromOT.Grouped.PieceLaw
import QromOT.Grouped.TranscriptLaw

/-! # Irreversible decisions in a receiver transcript -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype


def keyOf (x : Log S) : Option S.First := match x.stage with
  | .initial _ => none
  | .replied k _ | .finished k _ _ => some k

def lastOf (x : Log S) : Option (P.Pairs × Correction P) := match x.stage with
  | .finished _ M u => some (M,u)
  | _ => none

structure Progress (x y : Log S) : Prop where
  keys : keyOf x = none ∨ keyOf x = keyOf y
  last : lastOf x = none ∨ lastOf x = lastOf y

theorem progresses (f : Strategy S) (i : _) (x : Log S) :
    Progress x (action f i x).2 := by
  rcases x with ⟨a,v⟩
  have stay (y : Option S.Message) : Progress (⟨a,v⟩ : Log S) ⟨a,y⟩ :=
    ⟨.inr rfl,.inr rfl⟩
  have ht (y : Option S.Message) : Progress (⟨a,v⟩ : Log S) (tick f ⟨a,y⟩).2 := by
    cases a with
    | initial => exact ⟨.inl rfl,.inl rfl⟩
    | replied k p =>
      refine ⟨.inr ?_,.inl rfl⟩
      cases p <;> rcases y with _|(_|_|_|_) <;> rfl
    | finished => exact stay _
  rcases i with ⟨j,u⟩|⟨_,_⟩|q
  · fin_cases j <;> cases u <;> try exact stay _
    cases a with
    | initial => exact ⟨.inl rfl,.inl rfl⟩
    | replied k p => cases p <;> exact ⟨.inr rfl,.inl rfl⟩
    | finished => exact stay _
  · exact stay _
  · cases q with
    | read => exact stay _
    | inject j z => fin_cases j <;> first | exact stay _ | exact ht (some z)
    | deliver j => fin_cases j <;> first | exact stay _ | exact ht v

theorem tick_eq (f f' : Strategy S) (x : Log S)
    (ho : outbox f (tick f x).2.stage = outbox f' (tick f x).2.stage) :
    tick f x = tick f' x := by
  rcases x with ⟨a,v⟩
  cases a with
  | finished => rfl
  | initial p => rcases v with _|(_|_|_|_) <;> first | rfl | exact congrArg (fun z => (z,_)) ho
  | replied k p => cases p <;> rcases v with _|(_|_|_|_) <;> first | rfl | exact congrArg (fun z => (z,_)) ho

theorem step_eq (f f' : Strategy S) (i : _) (x : Log S)
    (ho : outbox f (action f i x).2.stage = outbox f' (action f i x).2.stage) :
    action f i x = action f' i x := by
  rcases i with ⟨_,_⟩|⟨_,_⟩|q
  · rfl
  · rfl
  · suffices network f q x = network f' q x by simp only [action,this]
    cases q with
    | read j =>
      change outbox f x.stage = outbox f' x.stage at ho
      simp only [network,ho]
    | inject j z => fin_cases j <;> first | rfl | exact tick_eq f f' _ ho
    | deliver j => fin_cases j <;> first | rfl | exact tick_eq f f' _ ho

theorem step_state (f f' : Strategy S) (i : _) (x : Log S) :
    (action f i x).2 = (action f' i x).2 := by
  have ht (y : Log S) : (tick f y).2 = (tick f' y).2 := by
    rcases y with ⟨a,v⟩
    cases a with
    | finished => rfl
    | initial p => rcases v with _|(_|_|_|_) <;> rfl
    | replied k p => cases p <;> rcases v with _|(_|_|_|_) <;> rfl
  rcases i with ⟨_,_⟩|⟨_,_⟩|q
  · rfl
  · rfl
  · cases q with
    | read => rfl
    | inject j z => fin_cases j <;> first | rfl | exact ht _
    | deliver j => fin_cases j <;> first | rfl | exact ht _

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
