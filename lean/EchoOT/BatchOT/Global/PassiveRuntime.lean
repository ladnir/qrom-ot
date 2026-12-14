import EchoOT.BatchOT.Global.PassiveView
import EchoOT.BatchOT.Global.OTEndpoint

/-! # Passive simulator for four-round OT on the shared setup

The simulator generates a private first flight and encrypted packet. It
reads the public challenge addressed by their digests. Only the ideal OT's
status and delivery port are needed after the simulated response.
-/
noncomputable section
namespace EchoOT.BatchOT.Global.PassiveRuntime
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Programmable SessionRouting ReceiverBasisRead
open EchoOT.BatchOT.Passive EchoOT.BatchOTq.Passive Receiver.Rows GlobalLayout
open ReceiverRuntime (Reg Schedule)
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

inductive Phase (P : Params)
  | keys | response | correction
  | payload (u : P.Choice)
  | finish (u : P.Choice) (Y : P.Pairs)
  | done (u : P.Choice) (Y : P.Pairs)

structure Active (P : Params) where
  v : Compact.PassiveView P
  phase : Phase P := .keys

def Active.fromSender (s : Active P) : Option (FS.Message P) :=
  match s.phase with
  | .keys | .response => none
  | .correction | .payload _ => some (.response (s.v.L,s.v.tg))
  | .finish _ Y | .done _ Y => some (.payload (s.v.ζ,Y))

def Active.fromReceiver (s : Active P) : Option (FS.Message P) :=
  match s.phase with
  | .keys => none
  | .response | .correction => some (.keys s.v.f1)
  | .payload u | .finish u _ | .done u _ => some (.correction (s.v.ab,u))

inductive Memory {P : Params} (H : RowHiding P)
  | fresh (c : PassiveCoins H)
  | active (s : Active P)

abbrev ReadSpec (P : Params) : ReceiverPhysicalTrigger.Read P → Type :=
  fun q => Word (q.1.outputBits P)
abbrev Actions (P : Params) := ReadSpec P ⊕ₒ (fun _ : OTBackdoor => OTBackdoorReply)

def viewAction (q : ReceiverPhysicalTrigger.Action P) :
    ProbOracleComp (Actions P) (ReceiverPhysicalTrigger.ActionSpec P q) :=
  match q with
  | .inl r => ProbOracleComp.query (spec := Actions P) (.inl r)
  | .inr _ => pure false

def back (q : OTBackdoor) : ProbOracleComp (Actions P) OTBackdoorReply :=
  ProbOracleComp.query (spec := Actions P) (.inr q)

def emit (x : FS.Message P) (p : Phase P) (s : Active P) :=
  (some x, {s with phase := p})

def advance (q : Schedule P) (s : Active P) :
    ProbOracleComp (Actions P) (Option (FS.Message P) × Active P) := do
  match q with
  | .read i => return (if i = 0 then s.fromSender else s.fromReceiver,s)
  | .inject _ _ => return (none,s)
  | .deliver i =>
    match i,s.phase with
    | 1,.keys => return emit (.keys s.v.f1) .response s
    | 0,.response => return emit (.response (s.v.L,s.v.tg)) .correction s
    | 1,.correction =>
      let .status st ← back .query | return (none,s)
      if !st.receiverReady then return (none,s)
      let u ← ProbOracleComp.sample (ProbComp.uniform (Fin P.n → ZMod 2))
      return emit (.correction (s.v.ab,u)) (.payload u) s
    | 0,.payload u =>
      let .status st ← back .query | return (none,s)
      if !st.senderReady then return (none,s)
      let Y ← ProbOracleComp.sample (ProbComp.uniform (Fin P.n → ZMod 2 → P.M))
      return emit (.payload (s.v.ζ,Y)) (.finish u Y) s
    | 1,.finish u Y =>
      let _ ← back .deliver
      return (none,{s with phase := .done u Y})
    | _,_ => return (none,s)

variable [Nonempty P.Table] [Nonempty P.Seed]

def step (H : RowHiding P) (q : Schedule P) (mem : Memory H) :
    ProbOracleComp (Actions P) (Option (FS.Message P) × Memory H) := do
  let s : Active P ← match mem with
    | .fresh c => do
      let v ← ProbOracleComp.simulate viewAction (PassiveView.readView H c (Classical.choice ‹Nonempty P.Table›))
      pure ({v := v} : Active P)
    | .active s => pure s
  let (y,t) ← advance q s
  return (y,.active t)

abbrev NetL (P : Params) := Sum.elim (LP P) (fun _ : OTEndpoint.Back P => Empty)
abbrev NetSpec (P : Params) :=
  netSpec (RoutedNetQ 2 (BatchInput P) (OTEndpoint.Back P))
    (RoutedNetR (OTOutput P.Output) OTEndpoint.Reply)
abbrev Native (P : Params) (Sid : Type) [Session Sid] :=
  ProbOracleComp (QPorts (Reg P Sid ⊕ Empty)
    (Sum.elim (NetL P) (PublicLend (addressBits P Sid) (answerBits P))) (NetSpec P ⊕ₒ PublicSpec))

def physical (sid : Sid) : (q : ReceiverPhysicalTrigger.Read P ⊕ OTBackdoor) →
    Native P Sid (Actions P q)
  | .inl ⟨h,x⟩ =>
    nativeWord (Sid := Sid) h <$>
      readPublic (OtherL := NetL P) (OtherSpec := NetSpec P) Function.Embedding.inl (encode sid h x)
  | .inr b => do
    let r ← ProbOracleComp.query (spec := QPorts (Reg P Sid ⊕ Empty)
      (Sum.elim (NetL P) (PublicLend (addressBits P Sid) (answerBits P))) (NetSpec P ⊕ₒ PublicSpec))
      (.inr ⟨.inl (.inr (.inl b)),(Function.Embedding.ofIsEmpty : Empty ↪ Reg P Sid ⊕ Empty)⟩)
    return match r with | .inr (.inl out) => out | _ => .ack

variable [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The passive controller has the same wire type as the two malicious-case
controllers. Its only setup import is public evaluation. -/
def simulator (sid : Sid) (encS : ProbComp P.EncCoins) (H : RowHiding P) :
    QGlobalExecAdversary 2 (BatchInput P) (OTOutput P.Output) (OTEndpoint.Back P)
      OTEndpoint.Reply (Schedule P) (Option (FS.Message P))
      (fun _ => PublicLend (addressBits P Sid) (answerBits P)) PublicSpec (fun _ => LP P)
      (ReceiverWrite.ClassicalL (OTEndpoint.Back P)) (ReceiverWrite.ClassicalL (Schedule P)) where
  Reg _ := Reg P Sid
  machine _ _ := {
    State := Memory H
    init := Memory.fresh <$> passiveCoins encS H
    handle := fun q s => ProbOracleComp.simulate (physical sid) (step H q s) }

end EchoOT.BatchOT.Global.PassiveRuntime
