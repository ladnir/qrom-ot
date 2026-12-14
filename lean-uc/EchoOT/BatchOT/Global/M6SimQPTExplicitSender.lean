import EchoOT.BatchOT.Global.M6SimQPTExplicitTraceLive
import EchoOT.BatchOT.Global.M6SimQPTSenderSparse
import EchoOT.BatchOT.Global.AuthSenderEval

/-! # Corrupt-sender simulator with explicit well-typed defaults -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact CorruptSender EchoOT.BatchOTq.Sender
open M6HonestQPTSparse (table)
open M6SimQPT SessionRouting

variable {P : Params} {Sid : Type} [Session Sid]

def senderMain (d : Defaults P) (sid : Sid) (x : P.Addr) :
    SenderRuntime.Runtime P Sid (P.Val x) := do
  let y ← SenderRuntime.readNative sid .main (code P.Addr x)
  return (Function.partialInv (mainEnc P x) y).getD (d.table x)

def senderSeed (d : Defaults P) (sid : Sid) (x : FS.Digests P) :
    SenderRuntime.Runtime P Sid P.Seed := do
  let y ← SenderRuntime.readNative sid .challenge (code (FS.Digests P) x)
  return (decode P.Seed y).getD d.seed

variable [Nonempty P.OutSeed]

def senderDraw(dflt : Defaults P) (sid : Sid) (cfg : SimConfig P) (d : BitVec P.wb)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) :
    SenderRuntime.Runtime P Sid (FS.SenderReads.Result P) := do
  let ab ← ProbOracleComp.sample (ProbComp.uniform P.OutSeed)
  let b ← ProbOracleComp.sample (ProbComp.uniform (P.Row → ZMod 2))
  let h ← SenderRuntime.readBind sid f.1
  let ρ ← senderSeed dflt sid (d,h)
  let t ← readTape (senderMain dflt sid) (readOrder (Compact.decisionHeader ρ)) []
  let u ← readTape (senderMain dflt sid)
    (readOrder (Compact.decisionTags ((table dflt.table t).viewAt f.1.1 ρ) ρ k f b)) t
  let v := Compact.decisionData cfg ((table dflt.table u).viewAt f.1.1 ρ) k f b ab
  if formatsOk f.1 && v.1 then
    let u ← ProbOracleComp.sample (ProbComp.uniform P.Choice)
    return some (ab,⟨u,v.2.1.getD 0,v.2.2⟩)
  else return none

def senderFirst(dflt : Defaults P) (sid : Sid) (s : SenderRuntime.Memory P) :
    SenderRuntime.Runtime P Sid (Option (FS.Message P) × SenderRuntime.Memory P) := do
  let t ← readTape (senderMain dflt sid) (readOrder (SimSender.firstSetup (P := P))) []
  let K := firstFlight s.n
  if ← SenderRuntime.install (Sid := Sid) (.sender K (firstPads s.n)
      (Sender.SimS.honestKeys (table dflt.table t) s.k)) then
    let d ← SenderRuntime.readFirst sid K
    let o := some (FS.Message.keys K)
    return (o,{s with phase := .checking d,fromReceiver := o})
  return (none,s)

def senderRecv(dflt : Defaults P) (sid : Sid) (cfg : SimConfig P) (s : SenderRuntime.Memory P) (m : FS.Message P) :
    SenderRuntime.Runtime P Sid (Option (FS.Message P) × SenderRuntime.Memory P) := do
  match s.phase,m with
  | .checking d,.response f =>
    let status ← SenderRuntime.callIdeal (P := P) (Sid := Sid) (.inr .query)
    if Sender.SimS.recvReady status then
      let r ← senderDraw dflt sid cfg d (Function.curry s.k) f
      match r with
      | none =>
        let _ ← SenderRuntime.callIdeal (P := P) (Sid := Sid) (.inr .abort)
        return (none,{s with phase := .done})
      | some (ab,fin) =>
        let o := some (FS.Message.correction (ab,fin.u))
        return (o,{s with phase := .waiting fin,fromReceiver := o})
    return (none,s)
  | .waiting fin,.payload Y =>
    let t ← readTape (senderMain dflt sid)
      (readOrder (Finset.univ.image (Compact.SimSender.outAddress Y.1 fin))) []
    let msgs := simPairs ((table dflt.table t).out Y.1) fin.D fin.ystar fin.u Y.2
    let _ ← SenderRuntime.callIdeal (P := P) (Sid := Sid) (.inl (0,.send msgs))
    let _ ← SenderRuntime.callIdeal (P := P) (Sid := Sid) (.inr .deliver)
    return (none,{s with phase := .done})
  | _,_ => return (none,s)

def senderSchedule(dflt : Defaults P) (sid : Sid) (cfg : SimConfig P) :
    ReceiverRuntime.Schedule P → SenderRuntime.Memory P →
      SenderRuntime.Runtime P Sid (Option (FS.Message P) × SenderRuntime.Memory P)
  | .deliver i,s => if i = 1 then match s.phase,s.fromSender with
    | .start,_ => senderFirst dflt sid s
    | _,some m => senderRecv dflt sid cfg s m
    | _,none => pure (none,s)
    else pure (none,s)
  | .inject i m,s => if i = 0 then senderRecv dflt sid cfg {s with fromSender := some m} m else pure (none,s)
  | .read i,s => pure (if i = 0 then s.fromSender else s.fromReceiver,s)


variable [Nonempty P.Table] [Nonempty P.Seed]

theorem senderSchedule_chosen (sid : Sid) (cfg : SimConfig P) (q : ReceiverRuntime.Schedule P)
    (s : SenderRuntime.Memory P) :
    senderSchedule chosenDefaults sid cfg q s = SenderRuntime.step sid cfg q s := by
  rw [sender_schedule_source]
  cases q <;> rfl

end EchoOT.BatchOT.Global.M6SimQPTExplicit
