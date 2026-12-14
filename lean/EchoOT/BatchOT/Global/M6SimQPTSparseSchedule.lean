import EchoOT.BatchOT.Global.M6SimQPTSparseNative

/-! # Sparse transcript in the receiver simulator's native schedule -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Receiver.Glue Receiver.Sim Receiver.HiddenSpike
open M6HonestQPTSparse (table)
open ReceiverRuntime (Runtime)

variable {P : Params} {Sid : Type} [Session Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]

def sourceKeys (sid : Sid) (encS : ProbComp P.EncCoins) (mem : ReceiverCore.Memory P) (K : P.Flight1) :
    Runtime P Sid (Option (FS.Message P) × ReceiverCore.Memory P) :=
  do
      let d ← ReceiverRuntime.readFirst sid K
      let ρ ← ReceiverRuntime.readChallenge sid (d,mem.h)
      let opposite ← ProbOracleComp.sample (ProbComp.uniform (P.Check → ZMod 2))
      let t ← readTape (ReceiverRuntime.readMain sid) (readOrder (packetReads K ∪ tagReads ρ)) []
      let u ← readTape (ReceiverRuntime.readMain sid)
        (readOrder (packetReads₂ K (table dfltTable t) ∪
          receiverTagCells mem.r mem.η ρ (table dfltTable t))) t
      let f4 : P.Flight4 :=
        ((rowsPart P encS).pkt (table dfltTable u) mem.r mem.η mem.ξ K ρ,
          tagsO mem.r mem.η (table dfltTable u) opposite ρ)
      let ok ← ReceiverRuntime.install (Sid := Sid) (f4.1,mem.h)
      let pre := {mem with phase := .wait3 K, out := some (.f2 mem.h), rOut := some (.f3 ρ)}
      return if ok then (some (.response f4),ReceiverWriteSource.afterF4 pre f4) else (none,mem)

omit [Nonempty P.Seed] [Nonempty P.Offset] in
def sourceCorrection (sid : Sid) (mem : ReceiverCore.Memory P) (f5 : P.Flight5) :
    Runtime P Sid (Option (FS.Message P) × ReceiverCore.Memory P) :=
  do
      let st ← ReceiverRuntime.callIdeal (Sid := Sid) (P := P) (.inr .query)
      if ready st then
        let _ ← ReceiverRuntime.callIdeal (Sid := Sid) (P := P) (.inl (1,.choose (chosen mem.r f5)))
        let _ ← ReceiverRuntime.callIdeal (Sid := Sid) (P := P) (.inr .deliver)
        let out ← ReceiverRuntime.callIdeal (Sid := Sid) (P := P) (.inl (1,.query))
        match out with
        | .inl (some (.delivered v)) =>
          let t ← readTape (ReceiverRuntime.readMain sid) (readOrder (receiverOutCells mem.r mem.ζ f5)) []
          let f6 : P.Flight6 := (mem.ζ, simF6 mem.r mem.ζ (table dfltTable t) f5 mem.oM v)
          return (some (.payload f6), {mem with phase := .done f5, out := some (.f6 f6), rOut := some (.f5 f5)})
        | _ => pure (none,{mem with rOut := some (.f5 f5)})
      else pure (none,{mem with rOut := some (.f5 f5)})

def sourceProcess (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (m : FS.Message P) : Runtime P Sid (Option (FS.Message P) × ReceiverCore.Memory P) :=
  match mem.phase,m with
  | .wait1,.keys K => sourceKeys sid encS mem K
  | .wait5,.correction f5 => sourceCorrection sid mem f5
  | _,_ => pure (none,{mem with rOut := some (FS.ReceiverExchange.encode m)})

theorem receiver_process_source (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (m : FS.Message P) :
    ReceiverRuntime.process sid encS mem m = sourceProcess sid encS mem m := by
  cases h : mem.phase <;> cases m <;> simp only [sourceProcess,h]
  case wait1.keys K => exact process_keys_sparse sid encS mem K h
  case wait5.correction f5 => exact process_correction_sparse sid encS mem f5 h
  all_goals
    change (ProbOracleComp.simulate (ReceiverRuntime.coreInterpret sid)
      (ReceiverCore.send encS {mem with rOut := some (FS.ReceiverExchange.encode _)}
        (FS.ReceiverExchange.encode _)) >>= _) = _
    simp [ReceiverCore.send, FS.ReceiverExchange.encode, h, ProbOracleComp.simulate_pure]

def sourceSchedule (sid : Sid) (encS : ProbComp P.EncCoins) :
    ReceiverRuntime.Schedule P → ReceiverRuntime.Memory P →
      Runtime P Sid (Option (FS.Message P) × ReceiverRuntime.Memory P)
  | .deliver i,s =>
    if i = 0 then match s.inbox with
      | none => pure (none,s)
      | some m => Prod.map id (fun core => {s with core := core}) <$> sourceProcess sid encS s.core m
    else pure (none,s)
  | .inject i m,s =>
    if i = 1 then Prod.map id (fun core => ⟨core,some m⟩) <$> sourceProcess sid encS s.core m
    else pure (none,s)
  | .read i,s =>
    pure ((if i = 0 then s.core.out.bind FS.ReceiverExchange.decode else s.inbox),s)

theorem receiver_schedule_source (sid : Sid) (encS : ProbComp P.EncCoins)
    (q : ReceiverRuntime.Schedule P) (s : ReceiverRuntime.Memory P) :
    ReceiverRuntime.step sid encS q s = sourceSchedule sid encS q s := by
  cases q <;> simp only [ReceiverRuntime.step,sourceSchedule,receiver_process_source]
  split <;> cases s.inbox <;> rfl

end EchoOT.BatchOT.Global.M6SimQPT
