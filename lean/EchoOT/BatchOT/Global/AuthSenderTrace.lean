import EchoOT.BatchOT.Global.SenderSchedule
import EchoOT.BatchOT.Global.AuthSenderEval

/-! A potential for successful sender schedule transitions. An intervening
outside activation can update the live table or the ideal OT state. -/
noncomputable section
namespace EchoOT.BatchOT.Global.AuthSender

open Cslib EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOT.CorruptSender
open SenderRuntime (Memory)
open ReceiverRuntime (Schedule)
open SenderSchedule (before schedule Result)

variable {P : Params} [Nonempty P.OutSeed]

def pending (s : Memory P) : ℕ := if before s then 1 else 0

def requests (s : Memory P) (q : Schedule P) : ℕ :=
  if before s && SenderRuntimeHybrid.trigger q then 1 else 0

/-- A successful activation uses a first-flight request precisely when it
consumes the pending phase. The table and ideal state are arbitrary. -/
theorem schedule_potential (cfg : SimConfig P) (t : FixedTables.Tables P)
    (s : Memory P) (ot : BatchState P) (q : Schedule P)
    (r : Result P) (hr : r ∈ (schedule cfg t s ot q).eval.support) :
    requests s q + pending r.1.2 = pending s := by
  have hb := (SenderSchedule.schedule_tape cfg t s ot q r hr).2.2
  unfold requests pending
  rw [hb]
  cases before s <;> cases SenderRuntimeHybrid.trigger q <;> decide

/-- Finite scheduling paths allow arbitrary intervening changes to outside
state. The local simulator memory alone is carried between activations. -/
inductive ScheduleTrace (cfg : SimConfig P) : Memory P → Memory P → ℕ → Prop
  | nil (s) : ScheduleTrace cfg s s 0
  | cons {s u : Memory P} {n : ℕ} (t : FixedTables.Tables P)
      (ot : BatchState P) (q : Schedule P) (r : Result P)
      (hr : r ∈ (schedule cfg t s ot q).eval.support)
      (hs : ScheduleTrace cfg r.1.2 u n) :
      ScheduleTrace cfg s u (requests s q + n)

theorem trace_potential {cfg : SimConfig P} {s u : Memory P} {n : ℕ}
    (h : ScheduleTrace cfg s u n) : n + pending u = pending s := by
  induction h with
  | nil => simp
  | cons t ot q r hr _ ih =>
    rw [Nat.add_assoc, ih, schedule_potential _ t _ ot q r hr]

theorem trace_write_bound {cfg : SimConfig P} {s u : Memory P} {n : ℕ}
    (h : ScheduleTrace cfg s u n) : n ≤ 1 := by
  have hp := trace_potential h
  unfold pending at hp
  cases hb : before s <;> simp [hb] at hp <;> omega


open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open AuthenticatedLayout (unpack)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] [Nonempty P.Seed] [Nonempty P.Table]

/-- The live bank changes exactly at the first delivery. -/
def nextSetup (s : Sid) (q : Schedule P) (m : Memory P)
    (g : AuthenticatedForward.SetupState P Sid) : AuthenticatedForward.SetupState P Sid :=
  if requests m q = 1 then
    let f := firstFlight m.n
    let keys := Sender.SimS.honestKeys (unpack g.lookup s).main m.k
    (g.program (.component (⟨s, none⟩ : Position Sid 2)) (write f (firstPads m.n) keys)).2
  else g

omit [Session Sid] [Nonempty P.Seed] [Nonempty P.Table] in
/-- Forgetting the setup representation leaves the historical finite schedule
on the live table, after the first write precisely when that write occurred. -/
theorem kernel_eq_schedule (s : Sid) (cfg : SimConfig P) (q : Schedule P) (m : Memory P)
    (ot : BatchState P) (g : AuthenticatedForward.SetupState P Sid) :
    let post := nextSetup s q m g
    kernel s cfg q m ot g =
      (schedule cfg (unpack post.lookup s) m ot q).eval.map (fun (r,ot') => (r,ot',post)) := by
  cases q with
  | read => simp [kernel, nextSetup, requests, SenderRuntimeHybrid.trigger, schedule, ProbComp.eval_pure]
  | inject i msg =>
    by_cases hi : i = 0 <;>
      simp [kernel, nextSetup, requests, SenderRuntimeHybrid.trigger, schedule, hi, ProbComp.eval_pure]
  | deliver i =>
    by_cases hi : i = 1
    · cases hp : m.phase <;> cases hm : m.fromSender <;>
        simp [kernel, nextSetup, requests, SenderRuntimeHybrid.trigger, schedule, hi, hp, hm,
          before, SenderSchedule.updateKeys, ProbComp.eval_pure]
    · simp [kernel, nextSetup, requests, SenderRuntimeHybrid.trigger, schedule, hi, ProbComp.eval_pure]


end EchoOT.BatchOT.Global.AuthSender
