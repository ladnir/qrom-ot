import QromOT.Security.FiatShamir.Passive.Adapter

/-! # The passive party and network schedule on fixed coins -/
noncomputable section
namespace QromOT.BatchOT.FS.PassiveExchange
open QromOT.BatchOTq Cslib Cslib.Crypto.Protocols.UC
open QromOT.BatchOTq.Passive (W0PState w0pNetC w0pInput)
variable {P : Params}

/-- Fixed coins for the private interactive run and the two FS tables. -/
structure Tape (P : Params) where
  T : P.Table
  G : P.BindTable
  H : Hashes P
  r : RecvCoins P
  s : SendCoins P
  unused : P.Seed

def Tape.p (t : Tape P) := transcript t.T t.G t.r t.s
def Tape.hashes (t : Tape P) := conditioned t.H.first t.H.challenge t.p
def Tape.r₄ (t : Tape P) := { t.r with ρ := t.unused }

theorem Tape.agree (t : Tape P) : seed t.hashes t.G t.p.keys t.p.reply.1 = t.r.ρ :=
  Function.update_self _ _ _

theorem Tape.reply (t : Tape P) : respond t.T t.hashes t.G t.s t.p.keys =
    (t.p.reply,Sender.delta t.T t.s t.r.ρ) := by
  dsimp only [respond]
  rw [show seed t.hashes t.G t.p.keys (Sender.packet t.T t.s t.p.keys) = t.r.ρ from t.agree]
  rfl

theorem Tape.check (t : Tape P) : FS.check t.T t.hashes t.G t.r₄ (t.hashes.first t.p.keys) t.p.reply =
    Receiver.onFlight4 t.T t.G t.r (some t.p.digest) (some t.p.reply) := by
  rw [check_eq_interactive,t.agree]
  rfl

inductive Phase (P : Params)
  | start | keys | response | aborted
  | correction (lab : P.Row → P.L) (u : P.Flight5)
  | payload (lab : P.Row → P.L) (u : P.Flight5) (Y : P.Flight6)
  | done (u : P.Flight5) (Y : P.Flight6) (o : P.Output)

structure Cursor (P : Params) where
  phase : Phase P := .start
  choice : Option P.Choice := none
  pairs : Option P.Pairs := none

def stage : Phase P → Stage
  | .start => .keys
  | .keys => .response
  | _ => .rest

def inbox (p : Prefix P) : Phase P → Option (Message P)
  | .start => none
  | .correction _ u | .payload _ u _ | .done u _ _ => some (.correction u)
  | _ => some (.keys p.keys)

def outbox (p : Prefix P) : Phase P → Option (Message P)
  | .start | .keys => none
  | .payload _ _ Y | .done _ Y _ => some (.payload Y)
  | _ => some (.response p.reply)

def ready (t : Tape P) (v : Cursor P) : Ready P :=
  ⟨t.hashes,some t.p,stage v.phase,outbox t.p v.phase,inbox t.p v.phase⟩

def realState (t : Tape P) (v : Cursor P) : State P where
  T := t.T
  bind := t.G
  H := t.hashes
  r := t.r₄
  s := t.s
  choice := v.choice
  pairs := v.pairs
  receiver := match v.phase with
    | .start => .start
    | .keys | .response => .checking (t.hashes.first t.p.keys)
    | .aborted => .done .aborted
    | .correction lab _ | .payload lab _ _ => .waiting lab
    | .done _ _ o => .done (.delivered o)
  sender := match v.phase with
    | .start | .keys => none
    | _ => some (t.p.reply,Sender.delta t.T t.s t.r.ρ)
  sentPayload := match v.phase with
    | .payload .. | .done .. => true
    | _ => false
  fromReceiver := inbox t.p v.phase
  fromSender := outbox t.p v.phase

def innerState (t : Tape P) (v : Cursor P) : W0PState P :=
  let base := prepared t.T t.G t.r t.s v.choice v.pairs
  match v.phase with
  | .start | .keys | .response => base
  | .aborted => {base with rcv := {base.rcv with phase := .aborted}}
  | .correction lab u => {base with rcv := {base.rcv with phase := .wait6 lab,out := some (.f5 u)}}
  | .payload lab u y => {base with rcv := {base.rcv with phase := .wait6 lab,out := some (.f5 u)},
                                   snd := {base.snd with phase := .done,out := some (.f6 y)}}
  | .done u y o => {base with rcv := {base.rcv with phase := .done o,out := some (.f5 u)},
                              snd := {base.snd with phase := .done,out := some (.f6 y)}}

def advance (t : Tape P) (i : Fin 2) (v : Cursor P) : Option (Message P) × Cursor P :=
  match i,v.phase with
  | 1,.start => (some (.keys t.p.keys),{ v with phase := .keys })
  | 0,.keys => (some (.response t.p.reply),{ v with phase := .response })
  | 1,.response =>
    match v.choice with
    | none => (none,v)
    | some σ =>
      match Receiver.onFlight4 t.T t.G t.r (some t.p.digest) (some t.p.reply) with
      | none => (none,{ v with phase := .aborted })
      | some lab =>
        let u : P.Flight5 := (t.r.ab,fun j => σ j + P.π (mix (P.outRow t.r.ab j) lab))
        (some (.correction u),{ v with phase := .correction lab u })
  | 0,.correction lab u =>
    match v.pairs with
    | none => (none,v)
    | some m =>
      match Sender.flight6 t.T t.s m (some (t.p.reply,Sender.delta t.T t.s t.r.ρ)) (some u) with
      | some Y => (some (.payload Y),{ v with phase := .payload lab u Y })
      | none => (none,v)
  | 1,.payload lab u Y =>
    match v.choice.bind (fun σ => Receiver.output t.T t.r σ (some lab) (some Y)) with
    | some o => (none,{ v with phase := .done u Y o })
    | none => (none,v)
  | _,_ => (none,v)

theorem realDelivery (t : Tape P) (i : Fin 2) (v : Cursor P) :
    (if i = 0 then senderStep (realState t v) else receiverStep true (realState t v)) =
      Prod.map id (realState t) (advance t i v) := by
  rcases v with ⟨ph,c,m⟩
  rcases fin_two_cases i with rfl | rfl <;> cases ph <;> try rfl
  · simp only [senderStep, realState, inbox, outbox, Tape.reply]
    rfl
  · cases m <;> rfl
  · cases c with
    | none => rfl
    | some σ =>
      simp only [one_ne_zero,ite_false,receiverStep,realState,outbox,advance]
      rw [t.check]
      cases hx : Receiver.onFlight4 t.T t.G t.r (some t.p.digest) (some t.p.reply) <;> rfl
  · cases c <;> rfl

theorem innerDelivery (t : Tape P) (i : Fin 2) (v : Cursor P) :
    (deliveryWith (M := StateM (W0PState P)) (fun j => w0pNetC (.deliver j)) i (ready t v)).run (innerState t v) =
      let (a,v') := advance t i v
      ((.inr a,ready t v'),innerState t v') := by
  rcases v with ⟨ph,c,m⟩
  rcases fin_two_cases i with rfl | rfl <;> cases ph <;> try rfl
  · cases m <;> rfl
  · cases c with
    | none => rfl
    | some σ =>
      dsimp only [deliveryWith,ready,stage,innerState,prepared,StateT.run,StateT.bind,bind,StateT.pure,pure,
        w0pNetC,W0PState.recv,receiverOn,advance]
      cases he : Receiver.onFlight4 t.T t.G t.r (some t.p.digest) (some t.p.reply) <;> simp only [Tape.p] at he ⊢ <;> simp only [RState.init,he] <;> rfl
  · cases c <;> rfl


def receiveInput (i : Fin 2) (x : BatchInput P) (v : Cursor P) : Option (OTOutput P.Output) × Cursor P :=
  match i,x with
  | 0,.send m => (none,{v with pairs := v.pairs.or (some m)})
  | 1,.choose σ => (none,{v with choice := v.choice.or (some σ)})
  | 1,.query =>
    match v.phase with
    | .done _ _ o => (some (.delivered o),v)
    | .aborted => (some .aborted,v)
    | _ => (none,v)
  | _,_ => (none,v)

theorem realInput (t : Tape P) (i : Fin 2) (x : BatchInput P) (v : Cursor P) :
    party ∅ i x (realState t v) = Prod.map id (realState t) (receiveInput i x v) := by
  rcases v with ⟨ph,c,m⟩
  rcases fin_two_cases i with rfl | rfl <;> cases x <;> cases ph <;> cases c <;> cases m <;> rfl

theorem innerInput (t : Tape P) (i : Fin 2) (x : BatchInput P) (v : Cursor P) :
    w0pInput i x (innerState t v) = Prod.map id (innerState t) (receiveInput i x v) := by
  rcases v with ⟨ph,c,m⟩
  rcases fin_two_cases i with rfl | rfl <;> cases x <;> cases ph <;> cases c <;> cases m <;> rfl

theorem freshInput (t : Tape P) (i : Fin 2) (x : BatchInput P) (c : Option P.Choice) (m : Option P.Pairs) :
    w0pInput i x (initial t.T t.G t.r t.s c m) =
      let (a,v') := receiveInput i x ⟨.start,c,m⟩
      (a,initial t.T t.G t.r t.s v'.choice v'.pairs) := by
  rcases fin_two_cases i with rfl | rfl <;> cases x <;> cases c <;> cases m <;> rfl

end QromOT.BatchOT.FS.PassiveExchange
