import EchoOT.BatchOT.Global.OTReal

/-! # Correspondence between native public reads and the FS state machine -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.OTReal
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable ReceiverPhysicalTrigger ReceiverHonestProgram
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid : Type} [DecidableEq Sid] [Nonempty P.Seed]

def uses (sid : Sid) (g : State P Sid) (s : FS.State P) : Prop :=
  s.T = (g.tables sid).main ∧ s.bind = (g.tables sid).bind ∧
    s.H = ⟨(g.tables sid).first,(g.tables sid).challenge⟩

theorem recv_eval (sid : Sid) (g : State P Sid) (s : FS.State P) (hs : uses sid g s)
    (dflt : P.Table) (start : Bool) :
    ProbOracleComp.runWith (algebraic sid) (recv dflt start (Local.ofFS s)) g =
      PMF.pure (Prod.map id Local.ofFS (FS.receiverStep start s),g) := by
  obtain ⟨hm,hb,hh⟩ := hs
  rcases s with ⟨T,b,H,r,c,choice,pairs,phase,reply,sent,fromS,fromR⟩
  dsimp only at hm hb hh
  subst T; subst b; subst H
  cases phase with
  | start =>
    cases start <;> simp [recv,FS.receiverStep,Local.ofFS,ReceiverRealReads.Memory.ofFS,
      firstFlight_eval,ProbOracleComp.runWith_pure]
  | done => rfl
  | checking d =>
    cases fromS <;> try cases ‹FS.Message P›
    all_goals try rfl
    cases choice with
    | none => rfl
    | some σ =>
      simp only [recv,FS.receiverStep,Local.ofFS,ReceiverRealReads.Memory.ofFS,
        ProbOracleComp.runWith_bind,checked_eval,PMF.pure_bind]
      split <;> rename_i h <;> rw [h] <;> rfl
  | waiting lab =>
    cases fromS <;> try cases ‹FS.Message P›
    all_goals try rfl
    cases choice with
    | none => rfl
    | some σ =>
      simp only [recv,FS.receiverStep,Local.ofFS,ReceiverRealReads.Memory.ofFS,Option.bind_some,
        ProbOracleComp.runWith_bind,decodePayload_eval,PMF.pure_bind]
      split <;> rename_i h <;> simp only [h] <;> rfl

theorem send_eval (sid : Sid) (g : State P Sid) (s : FS.State P) (hs : uses sid g s) (dflt : P.Table) :
    ProbOracleComp.runWith (algebraic sid) (send dflt (Local.ofFS s)) g =
      PMF.pure (Prod.map id Local.ofFS (FS.senderStep s),g) := by
  obtain ⟨hm,hb,hh⟩ := hs
  rw [send,ProbOracleComp.runWith_bind]
  erw [ReceiverRealReads.senderStep_eval sid g dflt s hm hb hh,PMF.pure_bind,ProbOracleComp.runWith_pure]
  simp only [Prod.map]
  have keep : (FS.senderStep s).2.r = s.r ∧ (FS.senderStep s).2.choice = s.choice ∧
      (FS.senderStep s).2.receiver = s.receiver := by
    unfold FS.senderStep
    split <;> simp
    split <;> simp
  simp only [Local.ofFS,keep.1,keep.2.1,keep.2.2,id_eq]

def toFS : Schedule P → ReceiverFSContext.ClassicalQuery P
  | .deliver i => .deliver i
  | .read i => .read i
  | .inject i m => .inject i m

def localStep (C : Finset (Fin 2)) (q : Schedule P) (s : FS.State P) : FS.Step P :=
  match q with
  | .deliver i => if i ∈ C then (none,s) else if i = 0 then FS.senderStep s else FS.receiverStep true s
  | .read i => (if i = 0 then s.fromSender else s.fromReceiver,s)
  | .inject i m =>
    if i ∉ C then (none,s) else
    if i = 0 then
      let u := {s with fromSender := some m}
      if 1 ∈ C then (none,u) else FS.receiverStep false u
    else
      let u := {s with fromReceiver := some m}
      if 0 ∈ C then (none,u) else FS.senderStep u

omit [Nonempty P.Seed] [DecidableEq Sid] in
theorem localStep_eq (C : Finset (Fin 2)) (q : Schedule P) (s : FS.State P) :
    FS.network C (toFS q).native s = pure (localStep C q s) := by
  cases q with
  | read | deliver => rfl
  | inject i m =>
    by_cases h : i ∈ C
    · by_cases h0 : i = 0
      · subst i
        simp [toFS,ReceiverFSContext.ClassicalQuery.native,FS.network,localStep,h]
      · simp [toFS,ReceiverFSContext.ClassicalQuery.native,FS.network,localStep,h,h0]
    · simp [toFS,ReceiverFSContext.ClassicalQuery.native,FS.network,localStep,h]

/-- Every real scheduling command evaluates to the original FS transition. Its
public setup is read-only, even on malformed traffic or repeated deliveries. -/
theorem network_eval (sid : Sid) (g : State P Sid) (C : Finset (Fin 2)) (dflt : P.Table)
    (q : Schedule P) (s : FS.State P) (hs : uses sid g s) :
    ProbOracleComp.runWith (algebraic sid) (network C dflt q (Local.ofFS s)) g =
      PMF.pure (Prod.map id Local.ofFS (localStep C q s),g) := by
  cases q with
  | read => rfl
  | deliver i =>
    unfold network localStep
    by_cases h : i ∈ C
    · simp [h]
    · by_cases h0 : i = 0
      · simp only [h,ite_false]
        rw [ite_eq_left h0,ite_eq_left h0]
        exact send_eval sid g s hs dflt
      · simpa only [h,ite_false,h0] using recv_eval sid g s hs dflt true
  | inject i m =>
    unfold network localStep
    by_cases h : i ∈ C
    · simp only [h,not_true_eq_false,ite_false]
      by_cases h0 : i = 0
      · simp only [h0,ite_true]
        by_cases h1 : 1 ∈ C
        · simp [h1,Local.ofFS,ReceiverRealReads.Memory.ofFS]
        · simp only [h1,ite_false]
          exact recv_eval sid g {s with fromSender := some m} hs dflt false
      · simp only [h0,ite_false]
        by_cases h' : 0 ∈ C
        · simp [h',Local.ofFS,ReceiverRealReads.Memory.ofFS]
        · simp only [h',ite_false]
          exact send_eval sid g {s with fromReceiver := some m} hs dflt
    · simp [h]

end EchoOT.BatchOT.Global.OTReal
