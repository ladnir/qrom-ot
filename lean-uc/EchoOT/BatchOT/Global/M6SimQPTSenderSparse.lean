import EchoOT.BatchOT.Global.M6SimQPTSparseWord
import EchoOT.BatchOT.Global.SenderRuntime

/-! # Sparse read transcripts of the actual corrupt-sender simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact CorruptSender EchoOT.BatchOTq.Sender
open M6HonestQPTSparse (table)

variable {P : Params} {Sid : Type} [Session Sid] [Nonempty P.Table] [Nonempty P.Seed]

private abbrev senderPhysical (sid : Sid)
    (q : QOp Empty ⊕ (Σ g, RO.lend P g ↪ Empty)) : SenderRuntime.Runtime P Sid (ROPorts P Empty q) :=
  ProbOracleComp.simulate (SenderRuntime.interpret sid) (FS.KeyMemory.core (fun _ => none) q)

private theorem senderPhysical_main (sid : Sid) (x : P.Addr) :
    ProbOracleComp.simulate (senderPhysical sid) (readMain x) = SenderRuntime.readMain sid x := by
  rw [readMain,ProbOracleComp.simulate_query]
  rfl

theorem sender_keys_sparse (sid : Sid) (k : P.Row × ZMod 2 → P.KeyCoins) :
    SenderRuntime.setupKeys sid k = (do
      let t ← readTape (SenderRuntime.readMain sid) (readOrder (SimSender.firstSetup (P := P))) []
      pure (Sender.SimS.honestKeys (table dfltTable t) k)) := by
  unfold SenderRuntime.setupKeys
  rw [ProbOracleComp.simulate_simulate]
  change ProbOracleComp.simulate (senderPhysical sid) (readEval _ _ _ _) = _
  rw [readEval_sparse]
  apply bind_congr
  intro t
  simp [readOrder,readTape,senderPhysical_main]

theorem sender_payload_sparse (sid : Sid) (fin : SimFin P) (Y : P.Flight6) :
    ProbOracleComp.simulate (SenderRuntime.interpret sid) (FS.SenderReads.payloadQ (fun _ => none) fin Y) = (do
      let t ← readTape (SenderRuntime.readMain sid)
        (readOrder (Finset.univ.image (Compact.SimSender.outAddress Y.1 fin))) []
      pure (simPairs ((table dfltTable t).out Y.1) fin.D fin.ystar fin.u Y.2)) := by
  unfold FS.SenderReads.payloadQ Compact.SimSender.readPairs
  rw [ProbOracleComp.simulate_simulate]
  change ProbOracleComp.simulate (senderPhysical sid) (readEval _ _ _ _) = _
  rw [readEval_sparse]
  apply bind_congr
  intro t
  simp [readOrder,readTape,senderPhysical_main]

theorem sender_decision_sparse (sid : Sid) (cfg : SimConfig P) (ρ : P.Seed)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (b : P.Row → ZMod 2) (ab : P.OutSeed) :
    ProbOracleComp.simulate (SenderRuntime.interpret sid) (FS.SenderReads.data (fun _ => none) cfg ρ k f b ab) = (do
      let t ← readTape (SenderRuntime.readMain sid) (readOrder (Compact.decisionHeader ρ)) []
      let u ← readTape (SenderRuntime.readMain sid)
        (readOrder (Compact.decisionTags ((table dfltTable t).viewAt f.1.1 ρ) ρ k f b)) t
      pure (Compact.decisionData cfg ((table dfltTable u).viewAt f.1.1 ρ) k f b ab)) := by
  unfold FS.SenderReads.data
  rw [ProbOracleComp.simulate_simulate]
  change ProbOracleComp.simulate (senderPhysical sid) (readEval _ _ _ _) = _
  rw [readEval_sparse]
  simp only [senderPhysical_main]

variable [Nonempty P.OutSeed]

def senderDrawSource (sid : Sid) (cfg : SimConfig P) (d : BitVec P.wb)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) :
    SenderRuntime.Runtime P Sid (FS.SenderReads.Result P) := do
  let ab ← ProbOracleComp.sample (ProbComp.uniform P.OutSeed)
  let b ← ProbOracleComp.sample (ProbComp.uniform (P.Row → ZMod 2))
  let h ← SenderRuntime.readBind sid f.1
  let ρ ← SenderRuntime.readChallenge sid (d,h)
  let t ← readTape (SenderRuntime.readMain sid) (readOrder (Compact.decisionHeader ρ)) []
  let u ← readTape (SenderRuntime.readMain sid)
    (readOrder (Compact.decisionTags ((table dfltTable t).viewAt f.1.1 ρ) ρ k f b)) t
  let v := Compact.decisionData cfg ((table dfltTable u).viewAt f.1.1 ρ) k f b ab
  if formatsOk f.1 && v.1 then
    let u ← ProbOracleComp.sample (ProbComp.uniform P.Choice)
    return some (ab,⟨u,v.2.1.getD 0,v.2.2⟩)
  else return none

theorem sender_draw_sparse (sid : Sid) (cfg : SimConfig P) (d : BitVec P.wb)
    (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) :
    ProbOracleComp.simulate (SenderRuntime.interpret sid) (FS.SenderReads.drawQ (fun _ => none) cfg d k f) =
      senderDrawSource sid cfg d k f := by
  unfold FS.SenderReads.drawQ senderDrawSource
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, FS.KeyMemory.bindRead,
    FS.KeyMemory.challengeRead, ProbOracleComp.simulate_query, SenderRuntime.interpret]
  apply bind_congr
  intro ab
  apply bind_congr
  intro b
  apply bind_congr
  intro h
  apply bind_congr
  intro ρ
  rw [sender_decision_sparse]
  simp only [bind_assoc,pure_bind]
  apply bind_congr
  intro t
  apply bind_congr
  intro u
  split <;> simp [ProbOracleComp.simulate_pure, ProbOracleComp.simulate_sample]

def senderFirstSource (sid : Sid) (s : SenderRuntime.Memory P) :
    SenderRuntime.Runtime P Sid (Option (FS.Message P) × SenderRuntime.Memory P) := do
  let t ← readTape (SenderRuntime.readMain sid) (readOrder (SimSender.firstSetup (P := P))) []
  let K := firstFlight s.n
  if ← SenderRuntime.install (Sid := Sid) (.sender K (firstPads s.n)
      (Sender.SimS.honestKeys (table dfltTable t) s.k)) then
    let d ← SenderRuntime.readFirst sid K
    let o := some (FS.Message.keys K)
    return (o,{s with phase := .checking d,fromReceiver := o})
  return (none,s)

omit [Nonempty P.OutSeed] in
theorem sender_first_source (sid : Sid) (s : SenderRuntime.Memory P) :
    SenderRuntime.first sid s = senderFirstSource sid s := by
  rw [SenderRuntime.first,sender_keys_sparse,senderFirstSource]
  simp only [bind_assoc,pure_bind]

def senderRecvSource (sid : Sid) (cfg : SimConfig P) (s : SenderRuntime.Memory P) (m : FS.Message P) :
    SenderRuntime.Runtime P Sid (Option (FS.Message P) × SenderRuntime.Memory P) := do
  match s.phase,m with
  | .checking d,.response f =>
    let status ← SenderRuntime.callIdeal (P := P) (Sid := Sid) (.inr .query)
    if Sender.SimS.recvReady status then
      let r ← senderDrawSource sid cfg d (Function.curry s.k) f
      match r with
      | none =>
        let _ ← SenderRuntime.callIdeal (P := P) (Sid := Sid) (.inr .abort)
        return (none,{s with phase := .done})
      | some (ab,fin) =>
        let o := some (FS.Message.correction (ab,fin.u))
        return (o,{s with phase := .waiting fin,fromReceiver := o})
    return (none,s)
  | .waiting fin,.payload Y =>
    let t ← readTape (SenderRuntime.readMain sid)
      (readOrder (Finset.univ.image (Compact.SimSender.outAddress Y.1 fin))) []
    let msgs := simPairs ((table dfltTable t).out Y.1) fin.D fin.ystar fin.u Y.2
    let _ ← SenderRuntime.callIdeal (P := P) (Sid := Sid) (.inl (0,.send msgs))
    let _ ← SenderRuntime.callIdeal (P := P) (Sid := Sid) (.inr .deliver)
    return (none,{s with phase := .done})
  | _,_ => return (none,s)

theorem sender_recv_source (sid : Sid) (cfg : SimConfig P) (s : SenderRuntime.Memory P) (m : FS.Message P) :
    SenderRuntime.recv sid cfg s m = senderRecvSource sid cfg s m := by
  cases h : s.phase <;> cases m <;> simp only [SenderRuntime.recv,senderRecvSource,h]
  · simp only [sender_draw_sparse]
    apply bind_congr
    intro st
    split
    · apply bind_congr
      rintro (_ | ⟨_,_⟩) <;> rfl
    · rfl
  · simp only [sender_payload_sparse,bind_assoc,pure_bind]

def senderScheduleSource (sid : Sid) (cfg : SimConfig P) :
    ReceiverRuntime.Schedule P → SenderRuntime.Memory P →
      SenderRuntime.Runtime P Sid (Option (FS.Message P) × SenderRuntime.Memory P)
  | .deliver i,s => if i = 1 then match s.phase,s.fromSender with
    | .start,_ => senderFirstSource sid s
    | _,some m => senderRecvSource sid cfg s m
    | _,none => pure (none,s)
    else pure (none,s)
  | .inject i m,s => if i = 0 then senderRecvSource sid cfg {s with fromSender := some m} m else pure (none,s)
  | .read i,s => pure (if i = 0 then s.fromSender else s.fromReceiver,s)

theorem sender_schedule_source (sid : Sid) (cfg : SimConfig P) (q : ReceiverRuntime.Schedule P)
    (s : SenderRuntime.Memory P) :
    SenderRuntime.step sid cfg q s = senderScheduleSource sid cfg q s := by
  cases q <;> simp only [SenderRuntime.step,senderScheduleSource,sender_first_source,sender_recv_source]
  split <;> cases s.phase <;> cases s.fromSender <;> rfl

end EchoOT.BatchOT.Global.M6SimQPT
