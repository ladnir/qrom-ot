import QromOT.Grouped.EightCheckpoint

/-! # Exact real scheduling on either side of verification -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000
variable {S : Suite}

namespace Checkpoint
abbrev receiverAt (T : S.Book) (start : Bool) (m : S.Memory) := (receiverStep start m).step T
abbrev networkAt (T : S.Book) (C : Finset (Fin 2)) (q : S.Schedule) (m : S.Memory) :=
  (network C q m).step T
open Honest (packet)
variable (T : S.Book) (k : S.KeysMsg) (r : S.TapeR) (s : S.TapeS)

def check (a : Request S) := verify (table T) S.decode r S.π k a.1

def realRule : Rule S := fun a =>
  (check T k r a).map fun x => (correct r S.π S.B a.2 x,receive (table T) r S.π S.B a.2 x)

def beforeReal (m : Before S) : S.Memory :=
  { r,s,choice := m.choice,fromSender := m.inbox
    rp := if m.started then .checking k else .start
    fromReceiver := if m.started then some (.keys k) else none }

def afterReal (m : After S) : S.Memory :=
  let x := check T k r m.req
  { r,s,choice := some m.req.2,fromSender := m.inbox
    rp := match x with
      | none => .done .aborted
      | some v => match m.payload with
        | none => .waiting v
        | some y => .done (.delivered (receive (table T) r S.π S.B m.req.2 v y))
    fromReceiver := decision k (realRule T k r m.req) }

def toReal : Trace S → S.Memory := Sum.elim (beforeReal k r s) (afterReal T k r s)

def resolveReal : ((Option S.Message × Before S) ⊕ Request S) → S.Step
  | .inl (a,m) => (a,beforeReal k r s m)
  | .inr a => (answer (realRule T k r a),afterReal T k r s (enter a))

theorem initial_check (R : S.ReplyMsg) (σ : (Bits S.n)) (start : Bool) :
    receiverAt T start (beforeReal k r s ⟨true,some σ,some (.response R)⟩) =
      resolveReal T k r s (.inr (R,σ)) := by
  simp only [receiverAt,receiverStep,plan,beforeReal,resolveReal,realRule,afterReal,enter,check,↓reduceIte]
  cases verify (table T) S.decode r S.π k R <;> rfl

theorem real_push (h : packet T r = k) (start : Bool) (m : Before S) :
    receiverAt T start (beforeReal k r s m) = resolveReal T k r s (push k start m) := by
  rcases m with ⟨_|_,c,v⟩
  · cases start
    · rfl
    · subst k; rfl
  · cases v with
    | none => cases c <;> rfl
    | some v =>
      cases v <;> cases c <;> first | rfl | exact initial_check T k r s _ _ _

theorem real_beforeNet (h : packet T r = k) (q : S.Schedule) (m : Before S) :
    networkAt T {0} q (beforeReal k r s m) = resolveReal T k r s (beforeNet k q m) := by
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
    (h : packet T r = k) (hg : localTable sid g = T)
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
      rw [show (network {0} q _).step _ = _ from real_beforeNet _ k r s h q m]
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
      rw [show (network {0} q _).step _ = _ from real_afterNet (localTable sid g) k r s q m]

end Checkpoint
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
