import EchoOT.BatchOT.Global.M6SimQPTExplicitSenderReads

/-! # Explicit defaults preserve the live corrupt-sender schedule -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact CorruptSender EchoOT.BatchOTq.Sender
open M6HonestQPTSparse (table)
open M6SimQPT SessionRouting AuthenticatedLayout GlobalLayout Programmable
open AuthSender (eval eval_bind eval_pure eval_sample eval_read eval_ideal eval_bindDigest OuterDevice)
open AuthenticatedForward (SetupState)
open ReceiverPhysicalTrigger (Size)

variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

set_option maxHeartbeats 1500000 in
theorem sender_live_draw (d₁ d₂ : Defaults P) (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (cfg : SimConfig P) (digest : BitVec P.wb) (ks : P.Row → ZMod 2 → P.KeyCoins)
    (f : P.Flight4) (ot : BatchState P) (g : SetupState P Sid) (z : OuterDevice (V := W) (Ref := Ref)) :
    eval sid k e (senderDraw d₁ sid cfg digest ks f) ot g (zeroExtend z (Size P Sid)) =
      eval sid k e (senderDraw d₂ sid cfg digest ks f) ot g (zeroExtend z (Size P Sid)) := by
  unfold senderDraw
  rw [eval_bind,eval_bind,eval_sample,PMF.bind_map,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext ab
  dsimp only [Function.comp_apply]
  rw [eval_bind,eval_bind,eval_sample,PMF.bind_map,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext b
  dsimp only [Function.comp_apply]
  rw [eval_bind,eval_bind,eval_bindDigest,PMF.pure_bind,PMF.pure_bind]
  dsimp only
  rw [eval_bind,eval_bind,sender_live_seed,sender_live_seed,PMF.pure_bind,PMF.pure_bind]
  dsimp only
  rw [eval_bind,eval_bind,sender_live_tape,sender_live_tape,PMF.pure_bind,PMF.pure_bind]
  dsimp only
  rw [eval_bind,eval_bind,sender_live_tape,sender_live_tape,PMF.pure_bind,PMF.pure_bind]
  dsimp only
  let T := unpack g.lookup sid
  let seed := T.challenge (digest,T.bind f.1)
  have h₁ := senderDecision_trace T.main T.bind d₁.table cfg seed ks f b ab
  have h₂ := senderDecision_trace T.main T.bind d₂.table cfg seed ks f b ab
  dsimp only at h₁ h₂
  erw [h₁,h₂]

omit [Nonempty P.OutSeed] in
theorem sender_live_first (d₁ d₂ : Defaults P) (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (s : SenderRuntime.Memory P) (ot : BatchState P) (g : SetupState P Sid)
    (z : OuterDevice (V := W) (Ref := Ref)) :
    eval sid k e (senderFirst d₁ sid s) ot g (zeroExtend z (Size P Sid)) =
      eval sid k e (senderFirst d₂ sid s) ot g (zeroExtend z (Size P Sid)) := by
  unfold senderFirst
  rw [eval_bind,eval_bind,sender_live_tape,sender_live_tape,PMF.pure_bind,PMF.pure_bind]
  dsimp only
  erw [senderKeys_trace (Hb := (unpack g.lookup sid).bind) (d := d₁.table),
    senderKeys_trace (Hb := (unpack g.lookup sid).bind) (d := d₂.table)]

theorem sender_live_recv (d₁ d₂ : Defaults P) (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (cfg : SimConfig P) (s : SenderRuntime.Memory P) (m : FS.Message P)
    (ot : BatchState P) (g : SetupState P Sid) (z : OuterDevice (V := W) (Ref := Ref)) :
    eval sid k e (senderRecv d₁ sid cfg s m) ot g (zeroExtend z (Size P Sid)) =
      eval sid k e (senderRecv d₂ sid cfg s m) ot g (zeroExtend z (Size P Sid)) := by
  cases h : s.phase <;> cases m <;> simp only [senderRecv,h]
  · rw [eval_bind,eval_bind,eval_ideal,PMF.pure_bind,PMF.pure_bind]
    dsimp only
    split
    · rw [eval_bind,eval_bind,sender_live_draw d₁ d₂]
    · rfl
  · rw [eval_bind,eval_bind,sender_live_tape,sender_live_tape,PMF.pure_bind,PMF.pure_bind]
    dsimp only
    erw [senderPayload_trace (Hb := (unpack g.lookup sid).bind) (d := d₁.table),
      senderPayload_trace (Hb := (unpack g.lookup sid).bind) (d := d₂.table)]

theorem sender_live_schedule_eq (d : Defaults P) (sid : Sid) (k : ℕ) (e : Empty ↪ W)
    (cfg : SimConfig P) (q : ReceiverRuntime.Schedule P) (s : SenderRuntime.Memory P)
    (ot : BatchState P) (g : SetupState P Sid) (z : OuterDevice (V := W) (Ref := Ref)) :
    eval sid k e (senderSchedule d sid cfg q s) ot g (zeroExtend z (Size P Sid)) =
      eval sid k e (SenderRuntime.step sid cfg q s) ot g (zeroExtend z (Size P Sid)) := by
  rw [← senderSchedule_chosen sid cfg q s]
  cases q <;> simp only [senderSchedule]
  · split
    · cases s.phase <;> cases s.fromSender <;>
        first | exact sender_live_first _ _ _ _ _ _ _ _ _ | exact sender_live_recv _ _ _ _ _ _ _ _ _ _ _ | rfl
    · rfl
  · split
    · exact sender_live_recv _ _ _ _ _ _ _ _ _ _ _
    · rfl

end EchoOT.BatchOT.Global.M6SimQPTExplicit
