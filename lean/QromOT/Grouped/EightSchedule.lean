module

public import QromOT.Grouped.EightReply
public import QromOT.Grouped.EightReceiver
public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer

/-! # Network schedule for a single-head transfer

Only the read program goes into the real machine. Each instruction also
has a pure interpretation at the current book and an exact public-read
cost. Inputs can arrive independently of network activations. -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Cslib Protocol QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 900000

open Cslib.Crypto.Protocols.UC
namespace Suite

variable (S : Suite)

inductive Request where
  | send (M : S.InputPairs)
  | choose (σ : Bits S.n)
  | query

abbrev Result := OTOutput (Fin S.n → Msg)

inductive Message where
  | keys (k : S.KeysMsg)
  | response (R : S.ReplyMsg)
  | correction (u : Correction S.n)
  | payload (Y : Payload S.n)

inductive Schedule where
  | deliver (i : Fin 2)
  | read (i : Fin 2)
  | inject (i : Fin 2) (m : S.Message)

inductive ReceiverPhase where
  | start
  | checking (k : S.KeysMsg)
  | waiting (x : Rows S.G)
  | done (v : S.Result)

inductive SenderPhase where
  | start
  | ready (b : S.Saved)
  | done

structure Memory where
  r : S.TapeR
  s : S.TapeS
  choice : Option (Bits S.n) := none
  pairs : Option S.InputPairs := none
  rp : S.ReceiverPhase := .start
  sp : S.SenderPhase := .start
  fromSender : Option S.Message := none
  fromReceiver : Option S.Message := none

abbrev Step := Option S.Message × S.Memory

structure Plan where
  code : S.Code S.Step
  step : S.Book → S.Step
  cost : ℕ
  runs : ∀ T, Runs T code (step T) cost

variable {S}

def plan {α : Type} (p : S.Code α) (v : S.Book → α) (n : ℕ)
    (h : ∀ T, Runs T p (v T) n) (f : α → S.Step) : S.Plan where
  code := p >>= fun x => pure (f x)
  step T := f (v T)
  cost := n
  runs T := (h T).thenPure

def idle (st : S.Memory) (m : Option S.Message := none) : S.Plan :=
  ⟨pure (m,st),fun _ => (m,st),0,fun T => done T _⟩

def party (C : Finset (Fin 2)) (i : Fin 2) (x : S.Request) (st : S.Memory) :
    Option S.Result × S.Memory :=
  if i ∈ C then (none,st) else
  match x with
  | .send m => if i = 0 ∧ st.pairs.isNone then (none,{st with pairs := some m}) else (none,st)
  | .choose σ => if i = 1 ∧ st.choice.isNone then (none,{st with choice := some σ}) else (none,st)
  | .query => match i, st.rp with
    | 1, .done v => (some v,st)
    | _, _ => (none,st)

def senderStep (st : S.Memory) : S.Plan :=
  match st.sp, st.fromReceiver with
  | .start, some (.keys k) =>
    plan _ _ _ (fun T => reply_runs T st.s k) fun R =>
      let m := some (Message.response R.1)
      (m,{st with sp := .ready R.2, fromSender := m})
  | .ready b, some (.correction u) =>
    match st.pairs with
    | some M =>
      plan _ _ _ (fun T => payload_runs T st.s b M u) fun Y =>
        let m := some (Message.payload Y)
        (m,{st with sp := .done, fromSender := m})
    | none => idle st
  | _,_ => idle st

def receiverStep (launch : Bool) (st : S.Memory) : S.Plan :=
  match st.rp, st.fromSender with
  | .start, _ => if launch then
      plan _ _ _ (fun T => start_runs T st.r) fun k =>
        let m := some (Message.keys k)
        (m,{st with rp := .checking k, fromReceiver := m})
    else idle st
  | .checking k, some (.response R) =>
    match st.choice with
    | none => idle st
    | some σ =>
      plan _ _ _ (fun T => check_runs T st.r k R) fun x =>
        match x with
        | none => (none,{st with rp := .done .aborted})
        | some b =>
          let m := some (Message.correction (correct st.r S.π S.B σ b))
          (m,{st with rp := .waiting b, fromReceiver := m})
  | .waiting x, some (.payload Y) =>
    match st.choice with
    | none => idle st
    | some σ =>
      plan _ _ _ (fun T => finish_runs T st.r σ x Y) fun v =>
        (none,{st with rp := .done (.delivered v)})
  | _,_ => idle st

def network (C : Finset (Fin 2)) (q : S.Schedule) (st : S.Memory) : S.Plan :=
  match q with
  | .deliver i => if i ∈ C then idle st else
      if i = 0 then senderStep st else receiverStep true st
  | .read i => idle st (if i = 0 then st.fromSender else st.fromReceiver)
  | .inject i m =>
    if i ∉ C then idle st else
    if i = 0 then
      let st' := {st with fromSender := some m}
      if 1 ∈ C then idle st' else receiverStep false st'
    else
      let st' := {st with fromReceiver := some m}
      if 0 ∈ C then idle st' else senderStep st'

def active (q : S.Schedule) : Fin 2 :=
  match q with
  | .read i | .deliver i => i
  | .inject i _ => i + 1

theorem saved_immutable (st : S.Memory) (b : S.Saved) (h : st.sp = .ready b)
    (C : Finset (Fin 2)) (q : S.Schedule) (T : S.Book) :
    let st' := ((network C q st).step T).2
    st'.sp = .ready b ∨ st'.sp = .done := by
  have hs (u : S.Memory) (hu : u.sp = .ready b) :
      ((senderStep u).step T).2.sp = .ready b ∨ ((senderStep u).step T).2.sp = .done := by
    unfold senderStep
    rw [hu]
    split <;> try contradiction
    all_goals try exact Or.inl hu
    split
    · exact Or.inr rfl
    · exact Or.inl hu
  have hr (u : S.Memory) (l : Bool) :
      ((receiverStep l u).step T).2.sp = u.sp := by
    unfold receiverStep
    split <;> (try split) <;> try rfl
    simp only [plan]
    split <;> rfl
  dsimp only [network]
  split <;> (repeat' split) <;> first | exact Or.inl h | exact hs _ h | rw [hr]; exact Or.inl h

end Suite
end QromOT.BatchOT.Grouped.Eight
