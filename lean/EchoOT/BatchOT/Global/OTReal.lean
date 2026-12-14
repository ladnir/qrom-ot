import EchoOT.BatchOT.Global.OTRealReads
import EchoOT.BatchOT.Global.ReceiverRealShared

/-! # Four-round OT using the public projection of the shared quantum oracle

The protocol stores tapes, inputs, phases, and the two wire mailboxes. It
computes every hash it needs through a basis query on the public port. When
the receiver is corrupt its unused tape is omitted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.OTReal
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable ReceiverRealReads ReceiverHonestProgram
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

structure Local (P : Params) where
  sender : ReceiverRealReads.Memory P
  r : RecvCoins P
  choice : Option P.Choice := none
  receiver : FS.ReceiverPhase P := .start

def Local.ofFS (st : FS.State P) : Local P :=
  ⟨Memory.ofFS st,st.r,st.choice,st.receiver⟩

def inputs (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P) (st : Local P) :
    Option (OTOutput P.Output) × Local P :=
  if i ∈ C then (none,st) else
  match x with
  | .send m => if i = 0 ∧ st.sender.pairs.isNone then (none,{st with sender.pairs := some m}) else (none,st)
  | .choose σ => if i = 1 ∧ st.choice.isNone then (none,{st with choice := some σ}) else (none,st)
  | .query => match i,st.receiver with
    | 1,.done o => (some o,st)
    | _,_ => (none,st)

theorem inputs_eq (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P) (st : FS.State P) :
    inputs C i x (Local.ofFS st) = Prod.map id Local.ofFS (FS.party C i x st) := by
  by_cases hi : i ∈ C
  · simp [inputs,FS.party,hi]
  · cases x with
    | send => simp only [inputs,FS.party,hi,ite_false,Local.ofFS,Memory.ofFS]; split <;> rfl
    | choose => simp only [inputs,FS.party,hi,ite_false,Local.ofFS]; split <;> rfl
    | query =>
      simp only [inputs,FS.party,hi,ite_false]
      fin_cases i <;> cases hs : st.receiver <;> simp [Local.ofFS,hs]

variable [Nonempty P.Seed]

def recv (dflt : P.Table) (start : Bool) (st : Local P) : Code P (Option (FS.Message P) × Local P) :=
  match st.receiver, st.sender.fromSender with
  | .start,_ => if start then do
      let (K,d) ← firstFlight dflt st.r
      let out := some (FS.Message.keys K)
      return (out,{st with receiver := .checking d,sender.fromReceiver := out})
    else pure (none,st)
  | .checking d,some (.response reply) =>
    match st.choice with
    | none => pure (none,st)
    | some σ => do
      match ← checked dflt st.r d reply with
      | none => return (none,{st with receiver := .done .aborted})
      | some lab =>
        let out := (Receiver.flight5 st.r σ (some lab)).map FS.Message.correction
        return (out,{st with receiver := .waiting lab,sender.fromReceiver := out})
  | .waiting lab,some (.payload Y) =>
    match st.choice with
    | none => pure (none,st)
    | some σ => do
      match ← decodePayload dflt st.r σ lab Y with
      | some o => return (none,{st with receiver := .done (.delivered o)})
      | none => return (none,st)
  | _,_ => pure (none,st)

def send (dflt : P.Table) (st : Local P) : Code P (Option (FS.Message P) × Local P) := do
  let (msg,s') ← senderStep dflt st.sender
  return (msg,{st with sender := s'})

def network (C : Finset (Fin 2)) (dflt : P.Table) (q : Schedule P) (st : Local P) :
    Code P (Option (FS.Message P) × Local P) :=
  match q with
  | .deliver i => if i ∈ C then pure (none,st) else if i = 0 then send dflt st else recv dflt true st
  | .read i => pure (if i = 0 then st.sender.fromSender else st.sender.fromReceiver,st)
  | .inject i m =>
    if i ∉ C then pure (none,st) else
    if i = 0 then
      let u := {st with sender.fromSender := some m}
      if 1 ∈ C then pure (none,u) else recv dflt false u
    else
      let u := {st with sender.fromReceiver := some m}
      if 0 ∈ C then pure (none,u) else send dflt u

variable [Nonempty P.Table] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Native global OT on all corruption sets. Both tapes are independent of
the global setup. With a corrupt receiver, the specialized sender machine
omits the unused receiver state and gives precisely the existing UC case. -/
def protocol (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :
    QGlobalProtocol 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P))
      (ReceiverReal.SetupL P Sid) PublicSpec (fun _ => ReceiverReal.Reg P Sid)
      (ReceiverReal.PL P) (ReceiverReal.NL P) :=
  fun κ C => if C = {1} then ReceiverReal.protocol sid encS κ C else {
    State := Local P
    init := do
      let r ← recvCoinsS P keyS
      let s ← sendCoinsS P encS
      return {sender := ⟨s,none,none,false,none,none⟩,r}
    handle
      | .inl (i,x) => fun st => pure (inputs C i x st)
      | .inr q => fun st => ProbOracleComp.simulate (ReceiverReal.interpret sid)
          (network C (Classical.choice ‹Nonempty P.Table›) q st) }

omit [DecidableEq Sid] in
@[simp] theorem receiver_machine (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) :
    protocol sid encS keyS κ {1} = ReceiverReal.protocol sid encS κ {1} := by simp [protocol]

theorem receiver_execution {AQ AR : Type} {LA : ℕ → AQ → Type} (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins)
    (A : QGlobalExecAdversary 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P))
      AQ AR (ReceiverReal.SetupL P Sid) PublicSpec (ReceiverReal.PL P) (ReceiverReal.NL P) LA)
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) AQ AR (ReceiverReal.SetupL P Sid)
      PublicSpec (ReceiverReal.PL P) LA) (κ : ℕ) (z : List Bool) :
    qgExec (ReceiverReal.publicSetup (P := P) (Sid := Sid)) (protocol sid encS keyS) A {1} Z κ z =
      qgExec (ReceiverReal.publicSetup (P := P) (Sid := Sid)) (ReceiverReal.protocol sid encS) A {1} Z κ z := by
  unfold qgExec qgExecMachine
  rw [receiver_machine]

end EchoOT.BatchOT.Global.OTReal
