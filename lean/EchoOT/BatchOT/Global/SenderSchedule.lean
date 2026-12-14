import EchoOT.BatchOT.Global.SenderWideLaw

/-! # Classical scheduling on both sides of the eager sender hybrid -/
noncomputable section
namespace EchoOT.BatchOT.Global.SenderSchedule
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable GlobalLayout CorruptSender
open SenderRuntime SenderActivations SenderIdealHost
open ReceiverRuntime (Schedule)
variable {P : Params} [Nonempty P.OutSeed]

def before (s : Memory P) : Bool :=
  match s.phase with
  | .start => true
  | _ => false

def updateKeys (s : Memory P) (d : BitVec P.wb) : Memory P :=
  {s with phase := .checking d,fromReceiver := some (.keys (firstFlight s.n))}

abbrev Result (P : Params) := (Option (FS.Message P) × Memory P) × BatchState P

def schedule (cfg : SimConfig P) (t : FixedTables.Tables P) (s : Memory P) (ot : BatchState P) :
    Schedule P → ProbComp (Result P)
  | .read i => pure ((if i = 0 then s.fromSender else s.fromReceiver,s),ot)
  | .inject i m => if i = 0 then SenderRecvLaw.recv cfg t {s with fromSender := some m} ot m
                   else pure ((none,s),ot)
  | .deliver i => if i = 1 then match s.phase,s.fromSender with
    | .start,_ => pure ((some (.keys (firstFlight s.n)),updateKeys s (t.first (firstFlight s.n))),ot)
    | _,some m => SenderRecvLaw.recv cfg t s ot m
    | _,none => pure ((none,s),ot)
    else pure ((none,s),ot)

def project (t : FixedTables.Tables P) (r : Result P) :
    Option (FS.Message P) × FS.SenderSim.Joint P := (r.1.1,privateState t r.1.2,r.2)

theorem project_schedule (cfg : SimConfig P) (t : FixedTables.Tables P) (s : Memory P)
    (ot : BatchState P) (q : Schedule P) :
    project t <$> schedule cfg t s ot q = SenderWideLaw.schedule cfg q (privateState t s,ot) := by
  have lift (s : Memory P) (m : FS.Message P) : project t <$> SenderRecvLaw.recv cfg t s ot m =
      Equiv.prodAssoc _ _ _ <$> FS.SenderSim.evalRecv cfg (privateState t s) ot m := by
    rw [← SenderRecvLaw.projection,Functor.map_map]
    rfl
  cases q with
  | read => rfl
  | inject i m =>
    by_cases hi : i = 0
    · simp only [schedule,SenderWideLaw.schedule,hi,ite_true,lift]
      rfl
    · simp [schedule,SenderWideLaw.schedule,hi,project]
  | deliver i =>
    by_cases hi : i = 1
    · simp only [schedule,SenderWideLaw.schedule,hi,ite_true,FS.SenderSim.deliverStep,privateState]
      cases hp : s.phase <;> cases hs : s.fromSender <;>
        simp only [hs,FS.SenderReads.PhaseAt,map_pure,project,updateKeys,FS.SenderSim.keyReply]
      all_goals first
        | rfl
        | solve | simp [privateState,hp,hs,FS.SenderReads.PhaseAt]
        | exact (by simpa only [privateState,hp,hs,FS.SenderReads.PhaseAt] using lift s _)
    · simp [schedule,SenderWideLaw.schedule,hi,project]

/-- Each receive transition retains the first-flight tape and preserves the
indicator for whether the first delivery has occurred. -/
theorem recv_tape (cfg : SimConfig P) (t : FixedTables.Tables P) (s : Memory P)
    (ot : BatchState P) (m : FS.Message P) (r : Result P)
    (h : r ∈ (SenderRecvLaw.recv cfg t s ot m).eval.support) :
    r.1.2.n = s.n ∧ r.1.2.k = s.k ∧ before r.1.2 = before s := by
  rcases hp : s.phase with _ | d | fin | _ <;> cases m <;>
    simp only [SenderRecvLaw.recv,hp,ProbComp.eval_pure,PMF.support_pure,Set.mem_singleton_iff] at h
    <;> try (subst r; simp [before,hp])
  split at h
  · simp only [ProbComp.eval_bind,PMF.mem_support_bind_iff] at h
    obtain ⟨a,_,h⟩ := h
    simp only [ProbComp.eval_pure,PMF.support_pure,Set.mem_singleton_iff] at h
    subst r
    rcases a with _ | ⟨ab,fin⟩ <;> simp [SenderRecvLaw.record,before,hp]
  · simp only [ProbComp.eval_pure,PMF.support_pure,Set.mem_singleton_iff] at h
    subst r
    simp

theorem schedule_tape (cfg : SimConfig P) (t : FixedTables.Tables P) (s : Memory P)
    (ot : BatchState P) (q : Schedule P) (r : Result P) (h : r ∈ (schedule cfg t s ot q).eval.support) :
    r.1.2.n = s.n ∧ r.1.2.k = s.k ∧
      before r.1.2 = (before s && !SenderRuntimeHybrid.trigger q) := by
  cases q with
  | read i =>
    simp only [schedule,ProbComp.eval_pure,PMF.support_pure,Set.mem_singleton_iff] at h
    subst r
    simp [SenderRuntimeHybrid.trigger]
  | inject i m =>
    by_cases hi : i = 0
    · simp only [schedule,hi,ite_true] at h
      simpa [SenderRuntimeHybrid.trigger,before] using recv_tape cfg t {s with fromSender := some m} ot m r h
    · simp only [schedule,hi,ite_false,ProbComp.eval_pure,PMF.support_pure,Set.mem_singleton_iff] at h
      subst r
      simp [SenderRuntimeHybrid.trigger]
  | deliver i =>
    by_cases hi : i = 1
    · cases hp : s.phase <;> cases hs : s.fromSender <;>
        simp only [schedule,hi,ite_true,hp,hs] at h
        <;> first
        | (simp only [ProbComp.eval_pure,PMF.support_pure,Set.mem_singleton_iff] at h
           subst r
           simp [SenderRuntimeHybrid.trigger,before,hp,hi,updateKeys])
        | (have hh := recv_tape _ _ _ _ _ _ h; simpa [before,hp,SenderRuntimeHybrid.trigger,hi] using hh)
    · simp only [schedule,hi,ite_false,ProbComp.eval_pure,PMF.support_pure,Set.mem_singleton_iff] at h
      subst r
      simp [SenderRuntimeHybrid.trigger,hi]

end EchoOT.BatchOT.Global.SenderSchedule
