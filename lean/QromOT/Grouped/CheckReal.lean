import QromOT.Grouped.Checkpoint
import QromOT.Grouped.RealRun

/-! # Exact real scheduling on either side of verification -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Checkpoint
variable (T : S.Table) (k : S.First) (r : S.Receiver) (s : S.Sender)

def check (a : Request S) := verify T r (T ⟨.first,k⟩) a.1

def realRule : Rule S := fun a =>
  (check T k r a).map fun x => (correct r a.2 x,receive T r a.2 x)

def beforeReal (m : Before S) : S.Memory :=
  { r,s,choice := m.choice,fromSender := m.inbox
    phase := if m.started then .checking (T ⟨.first,k⟩) else .start
    fromReceiver := if m.started then some (.keys k) else none }

def afterReal (m : After S) : S.Memory :=
  let x := check T k r m.req
  { r,s,choice := some m.req.2,fromSender := m.inbox
    phase := match x with
      | none => .done .aborted
      | some v => match m.payload with
        | none => .waiting v
        | some y => .done (.delivered (receive T r m.req.2 v y))
    fromReceiver := decision k (realRule T k r m.req) }

def toReal : Trace S → S.Memory := Sum.elim (beforeReal T k r s) (afterReal T k r s)

def resolveReal : ((Option S.Message × Before S) ⊕ Request S) → S.Step
  | .inl (a,m) => (a,beforeReal T k r s m)
  | .inr a => (answer (realRule T k r a),afterReal T k r s (enter a))

theorem initial_check (R : S.Response) (σ : P.Choice) (start : Bool) :
    receiverAt T start (beforeReal T k r s ⟨true,some σ,some (.response R)⟩) =
      resolveReal T k r s (.inr (R,σ)) := by
  simp only [receiverAt,beforeReal,resolveReal,realRule,afterReal,enter,check,↓reduceIte]
  cases verify T r (T ⟨.first,k⟩) R <;> rfl

theorem real_push (h : first T r = k) (start : Bool) (m : Before S) :
    receiverAt T start (beforeReal T k r s m) = resolveReal T k r s (push k start m) := by
  rcases m with ⟨_|_,c,v⟩
  · cases start
    · rfl
    · subst k; rfl
  · cases v with
    | none => cases c <;> rfl
    | some v =>
      cases v <;> cases c <;> first | rfl | exact initial_check T k r s _ _ _

theorem real_beforeNet (h : first T r = k) (q : S.Schedule) (m : Before S) :
    networkAt T {0} q (beforeReal T k r s m) = resolveReal T k r s (beforeNet k q m) := by
  cases q with
  | read i => fin_cases i <;> rfl
  | deliver i =>
    fin_cases i
    · rfl
    · exact real_push T k r s h true m
  | inject i msg =>
    fin_cases i
    · exact real_push T k r s h false {m with inbox := some msg}
    · rfl

theorem real_advance (m : After S) (start : Bool) :
    receiverAt T start (afterReal T k r s m) = (none,afterReal T k r s (advance m)) := by
  rcases m with ⟨a,v,p⟩
  cases v with
  | none => cases p <;> unfold afterReal <;> dsimp only [advance] <;>
      cases check T k r a <;> rfl
  | some v =>
    cases v <;> cases p <;> unfold afterReal <;> dsimp only [advance] <;>
      cases check T k r a <;> rfl

theorem real_afterNet (q : S.Schedule) (m : After S) :
    networkAt T {0} q (afterReal T k r s m) =
      let y := afterNet k (realRule T k r m.req) q m
      (y.1,afterReal T k r s y.2) := by
  cases q with
  | read i => fin_cases i <;> rfl
  | deliver i =>
    fin_cases i
    · rfl
    · exact real_advance T k r s m true
  | inject i msg =>
    fin_cases i
    · exact real_advance T k r s {m with inbox := some msg} false
    · rfl

theorem classical_real {Sid : Type} (sid : Sid) (g : State Sid S.Value)
    (h : first T r = k) (hg : localTable sid g = T)
    (i : _) (m : Trace S) :
    (plainReal sid {0} S).classical i (toReal T k r s m,g) =
      let y := step k (realRule T k r) i m
      PMF.pure (y.1,toReal T k r s y.2,g) := by
  subst T
  cases m with
  | inl m =>
    rcases i with ⟨j,u⟩|⟨_,_⟩|q
    · fin_cases j
      · rfl
      rcases m with ⟨_|_,_|_,v⟩ <;> cases u <;> rfl
    · rfl
    · dsimp only [plainReal,toReal,Sum.elim_inl,step,pre]
      rw [real_beforeNet _ _ _ _ h]
      cases beforeNet k q m with
      | inl y => cases y; rfl
      | inr a => rfl
  | inr m =>
    rcases i with ⟨j,u⟩|⟨_,_⟩|q
    · fin_cases j
      · rfl
      cases u <;> try rfl
      dsimp only [plainReal,toReal,Sum.elim_inr,step,post,party,afterReal,realRule]
      cases check (localTable sid g) k r m.req <;> cases m.payload <;> rfl
    · rfl
    · dsimp only [plainReal,toReal,Sum.elim_inr,step,post]
      rw [real_afterNet]

end Checkpoint
end QromOT.BatchOT.Grouped.Shape.Encoding
