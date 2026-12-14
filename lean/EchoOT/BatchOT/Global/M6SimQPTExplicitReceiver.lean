import EchoOT.BatchOT.Global.M6SimQPTReceiverPlan
import EchoOT.BatchOT.Global.M6SimQPTFallback

/-! # Receiver simulator with explicit well-typed defaults -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Probability
open EchoOT.BatchOT EchoOT.BatchOTq Compact Receiver.Glue Receiver.Sim Receiver.HiddenSpike
open M6SimQPT M6HonestQPTSparse SessionRouting

variable {P : Params}

structure Defaults (P : Params) where
  table : P.Table
  seed : P.Seed

abbrev chosenDefaults [Nonempty P.Table] [Nonempty P.Seed] : Defaults P :=
  ⟨dfltTable,Classical.choice ‹Nonempty P.Seed›⟩

variable {Sid : Type} [Session Sid]

def readMain (defaults : Defaults P) (sid : Sid) (x : P.Addr) :
    ReceiverRuntime.Runtime P Sid (P.Val x) := do
  let y ← ReceiverRuntime.readNative sid .main (code P.Addr x)
  return (Function.partialInv (mainEnc P x) y).getD (defaults.table x)

def readChallenge (defaults : Defaults P) (sid : Sid) (x : FS.Digests P) :
    ReceiverRuntime.Runtime P Sid P.Seed := do
  let y ← ReceiverRuntime.readNative sid .challenge (code (FS.Digests P) x)
  return (decode P.Seed y).getD defaults.seed

variable [Nonempty P.Offset]

def receiverKeys (defaults : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (K : P.Flight1) :
    ReceiverRuntime.Runtime P Sid (CorrectionResult P) := do
  let d ← ReceiverRuntime.readFirst sid K
  let ρ ← readChallenge defaults sid (d,mem.h)
  let opposite ← ProbOracleComp.sample (ProbComp.uniform (P.Check → ZMod 2))
  let t ← readTape (readMain defaults sid) (readOrder (packetReads K ∪ tagReads ρ)) []
  let u ← readTape (readMain defaults sid)
    (readOrder (packetReads₂ K (table defaults.table t) ∪ receiverTagCells mem.r mem.η ρ (table defaults.table t))) t
  let f4 : P.Flight4 :=
    ((rowsPart P encS).pkt (table defaults.table u) mem.r mem.η mem.ξ K ρ,
      tagsO mem.r mem.η (table defaults.table u) opposite ρ)
  let ok ← ReceiverRuntime.install (Sid := Sid) (f4.1,mem.h)
  return keysResult mem K ρ f4 ok

omit [Nonempty P.Offset] in
def receiverCorrection (defaults : Defaults P) (sid : Sid)
    (mem : ReceiverCore.Memory P) (f5 : P.Flight5) :
    ReceiverRuntime.Runtime P Sid (CorrectionResult P) := do
  let st ← ReceiverRuntime.callIdeal (Sid := Sid) (.inr .query)
  if ready st then
    let _ ← ReceiverRuntime.callIdeal (Sid := Sid) (.inl (1,.choose (chosen mem.r f5)))
    let _ ← ReceiverRuntime.callIdeal (Sid := Sid) (.inr .deliver)
    let out ← ReceiverRuntime.callIdeal (Sid := Sid) (.inl (1,.query))
    match out with
    | .inl (some (.delivered v)) =>
      let t ← readTape (readMain defaults sid) (readOrder (receiverOutCells mem.r mem.ζ f5)) []
      return correctionPayload mem f5 v (table defaults.table t)
    | _ => pure (correctionQuiet mem f5)
  else pure (correctionQuiet mem f5)

def runReceiver (defaults : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins) (s : ReceiverCore.Memory P) :
    ReceiverPlan P → ReceiverRuntime.Runtime P Sid (ReceiverResult P)
  | .quiet r => pure r
  | .keys K inbox => (fun r => (r.1,⟨r.2,inbox⟩)) <$> receiverKeys defaults sid encS s K
  | .correction f5 inbox => (fun r => (r.1,⟨r.2,inbox⟩)) <$> receiverCorrection defaults sid s f5

def receiverSchedule (defaults : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins)
    (q : ReceiverRuntime.Schedule P) (s : ReceiverRuntime.Memory P) :
    ReceiverRuntime.Runtime P Sid (ReceiverResult P) :=
  runReceiver defaults sid encS s.core (receiverPlan q s)

variable [Nonempty P.Table] [Nonempty P.Seed]

theorem receiverSchedule_chosen (sid : Sid) (encS : ProbComp P.EncCoins)
    (q : ReceiverRuntime.Schedule P) (s : ReceiverRuntime.Memory P) :
    receiverSchedule chosenDefaults sid encS q s = ReceiverRuntime.step sid encS q s := by
  rw [receiver_plan_eq]
  unfold receiverSchedule
  cases receiverPlan q s <;> rfl

end EchoOT.BatchOT.Global.M6SimQPTExplicit
