import EchoOT.BatchOT.Global.AuthenticatedForwardHost
import EchoOT.BatchOT.Global.AuthenticatedTables
import EchoOT.BatchOT.Global.ReceiverRuntimeCosts
import EchoOT.BatchOT.Global.AuthReceiverReplayLegacy
import EchoOT.BatchOT.Global.AuthenticatedIdealPrefix

/-! # The receiver's private write in the native ideal execution

We relate the two interpreters on a whole activation, preserving the actual
device operations and the OT state. The guarded interpreter is only used
as an intermediate experiment. The authenticated setup accepts every
authorized request, and enforces no bound on its number.
-/

noncomputable section
namespace EchoOT.BatchOT.Global.AuthNativeReceiver

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open EchoOT.BatchOTq Compact AuthenticatedLayout AuthenticatedForward
open ReceiverRuntimeCosts
open ReceiverRuntime (Runtime RuntimeSpec)
open OracleComp (IsCostBounded)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed]
variable {V α β : Type}

private def invoke (sid : Sid) (k : ℕ) (e : Empty ↪ V) (Y : Runtime P Sid α)
    (ot : BatchState P) (g : SetupState P Sid) :=
  hostRuntime sid k e (ProbOracleComp.simulate (redirect sid {1}) Y) ot g

private theorem invoke_bind (sid : Sid) (k : ℕ) (e : Empty ↪ V)
    (Y : Runtime P Sid α) (f : α → Runtime P Sid β) (ot : BatchState P) (g : SetupState P Sid) :
    invoke sid k e (Y >>= f) ot g =
      (invoke sid k e Y ot g >>= fun (x,t,g') => invoke sid k e (f x) t g') := by
  unfold invoke hostRuntime
  erw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_bind, Machine.runFrom_bind]
  rfl

private def Related (sid : Sid) (b : ℕ) (g : SetupState P Sid) (old : Programmable.State P Sid) :=
  g.lookup = readTables old.tables ∧
    (0 < b → old.registered sid = none ∧ old.spent sid = false ∧ b ≤ 1)

private def attach {G : Type} (g : G) (p : α × BatchState P) := (p.1,p.2,g)

set_option maxHeartbeats 1400000 in
private theorem instruction (sid : Sid) (k : ℕ) (e : Empty ↪ V)
    (q : ℕ ⊕ Call P Sid) (ot : BatchState P) (g : SetupState P Sid)
    (old : Programmable.State P Sid) (b : ℕ)
    (hr : Related sid (b + cost .install q) g old) :
    ∃ (u : SetupState P Sid) (v : Programmable.State P Sid)
        (D : ProbOracleComp (ClosedPorts (V ⊕ StockReg P Sid))
          (probOracleSpec (RuntimeSpec P Sid) q × BatchState P)),
      Related sid b u v ∧ (cost .install q = 0 → u = g ∧ v = old) ∧
      invoke sid k e (OracleComp.query q) ot g = attach u <$> D ∧
      ReceiverIdealHost.hostRuntime sid k e (OracleComp.query q) ot old = attach v <$> D := by
  have keep : Related sid b g old :=
    ⟨hr.1, fun h => by
      obtain ⟨hf, hu, h₁⟩ := hr.2 (by omega)
      exact ⟨hf,hu,by omega⟩⟩
  let mount : ReceiverRuntime.W P Sid ↪ V ⊕ StockReg P Sid :=
    (compWires (OP := Empty)).trans
      ((compWires (OP := Empty)).trans (resolve e))
  rcases q with j | op | ⟨(⟨i,x⟩ | back) | pub, w⟩
  · exact ⟨g,old,(fun x => (x,ot)) <$> OracleComp.query (spec := probOracleSpec (ClosedPorts (V ⊕ StockReg P Sid))) (.inl j),keep,(fun _ => ⟨rfl,rfl⟩),rfl,rfl⟩
  · exact ⟨g,old,(fun x => (x,ot)) <$> ProbOracleComp.query
      (spec := ClosedPorts (V ⊕ StockReg P Sid)) (.inl
        (op.map mount)),keep,(fun _ => ⟨rfl,rfl⟩),rfl,rfl⟩
  · refine ⟨g,old,pure (let r := ReceiverIdeal.idealStep (.inl ⟨i,x⟩) ot; (Sum.map id Sum.inl r.1,r.2)),keep,(fun _ => ⟨rfl,rfl⟩),?_ ,?_⟩ <;>
      rcases fin_two_cases i with rfl | rfl <;> cases x <;> rfl
  · rcases back with q | req
    · refine ⟨g,old,pure (let r := ReceiverIdeal.idealStep (.inr q) ot; (Sum.map id Sum.inl r.1,r.2)),keep,(fun _ => ⟨rfl,rfl⟩),?_,?_⟩ <;> cases q <;> rfl
    · change Related sid (b + 1) g old at hr
      obtain ⟨hf,hu,h₁⟩ := hr.2 (by omega)
      let u := g.program (.component (⟨sid, none⟩ : Position Sid 2)) (write req)
      let v := Programmable.installFresh old sid (.receiver req.1 req.2)
      have hp : v.1 = u.1 ∧ u.2.lookup = readTables v.2.tables :=
        program_agrees sid req old g hr.1 hf hu
      refine ⟨u.2,v.2,pure (.inr (.inr v.1),ot),⟨hp.2,fun _ => by omega⟩,(by intro h; contradiction),?_,rfl⟩
      rw [hp.1]
      rfl
  · cases pub
    refine ⟨g,old,(fun x => (x,ot)) <$> WriteExecution.evalOn
      (w.trans mount)
      (xorGate (Programmable.answer (GlobalLayout.layout P Sid) {tables := unpack g.lookup})),
      keep,(fun _ => ⟨rfl,rfl⟩),?_,?_⟩
    · rw [← answer_lookup]
      rfl
    · rw [hr.1,unpack_read]
      rfl

private theorem compare_bind (sid : Sid) (k : ℕ) (e : Empty ↪ V) (Y : Runtime P Sid α)
    (ot : BatchState P) (g : SetupState P Sid) (old : Programmable.State P Sid) (b : ℕ)
    (hc : IsCostBounded (cost .install) Y b) (hr : Related sid b g old)
    (F : α × BatchState P × SetupState P Sid → ProbOracleComp (ClosedPorts (V ⊕ StockReg P Sid)) β)
    (G : α × BatchState P × Programmable.State P Sid →
      ProbOracleComp (ClosedPorts (V ⊕ StockReg P Sid)) β)
    (h : ∀ x t (u : SetupState P Sid) (v : Programmable.State P Sid),
      (b = 0 → u = g ∧ v = old) → u.lookup = readTables v.tables → F (x,t,u) = G (x,t,v)) :
    (invoke sid k e Y ot g >>= F) =
      (ReceiverIdealHost.hostRuntime sid k e Y ot old >>= G) := by
  induction hc generalizing g old ot with
  | pure a n =>
    have he : invoke sid k e (pure a) ot g = pure (a,ot,g) := by
      unfold invoke hostRuntime
      erw [ProbOracleComp.simulate_pure, Machine.runFrom_pure]
      rfl
    rw [he,ReceiverIdealHost.hostRuntime_pure,pure_bind,pure_bind]
    exact h _ _ _ _ (fun _ => ⟨rfl,rfl⟩) hr.1
  | liftBind q cont n _ ih =>
    obtain ⟨u,v,D,hu,hk,hu₁,hu₂⟩ := instruction sid k e q ot g old n hr
    erw [invoke_bind,ReceiverIdealHost.hostRuntime_bind,hu₁,hu₂,
      bind_assoc,bind_assoc,bind_map_left,bind_map_left]
    apply bind_congr
    intro p
    apply ih p.1 p.2 u v hu
    intro x t u' v' h'
    apply h
    intro hz
    have hh := hk (by omega)
    exact ⟨(h' (by omega)).1.trans hh.1,(h' (by omega)).2.trans hh.2⟩

variable [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

open scoped Classical in
def allowance (mem : ReceiverCore.Memory P) : FS.Message P → ℕ
  | .keys _ => if mem.phase = .wait1 then 1 else 0
  | _ => 0

omit [DecidableEq Sid] [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem process_budget (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (m : FS.Message P) :
    IsCostBounded (cost .install) (ReceiverRuntime.process sid encS mem m) (allowance mem m) := by
  have hs : IsCostBounded (cost .install)
      (ProbOracleComp.simulate (ReceiverRuntime.coreInterpret sid)
        (ReceiverCore.send encS {mem with rOut := some (FS.ReceiverExchange.encode m)}
          (FS.ReceiverExchange.encode m))) 0 := by
    apply ProbOracleComp.isCostBounded_simulate (cost := fun _ => 0)
      (cost' := callCost .install)
    · exact coreInterpret_cost .install sid
    exact IsCostBounded.of_forall_cost_eq_zero (by rintro (_ | _) <;> rfl) _
  cases m with
  | keys K =>
    rw [allowance]
    split
    · exact process_any_keys_install sid encS mem K
    · rw [ReceiverRuntime.process_repeat_keys sid encS mem K (by assumption)]
      exact .pure _ _
  | response _ | correction _ | payload _ =>
    unfold ReceiverRuntime.process
    refine (IsCostBounded.bind (m := 0) hs ?_).mono (Nat.zero_le _)
    rintro ⟨r,t⟩; exact .pure _ _

omit [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt] in
private theorem passive_bind {γ : Type} (sid : Sid) (k : ℕ) (e : Empty ↪ V)
    (Y : Runtime P Sid α) (f : α → Runtime P Sid β)
    (ot : BatchState P) (g : SetupState P Sid) (old : Programmable.State P Sid)
    (hc : IsCostBounded (cost .install) Y 0) (hr : g.lookup = readTables old.tables)
    (F : β × BatchState P × SetupState P Sid → ProbOracleComp (ClosedPorts (V ⊕ StockReg P Sid)) γ)
    (G : β × BatchState P × Programmable.State P Sid →
      ProbOracleComp (ClosedPorts (V ⊕ StockReg P Sid)) γ)
    (h : ∀ x t, (invoke sid k e (f x) t g >>= F) =
      (ReceiverIdealHost.hostRuntime sid k e (f x) t old >>= G)) :
    (invoke sid k e (Y >>= f) ot g >>= F) =
      (ReceiverIdealHost.hostRuntime sid k e (Y >>= f) ot old >>= G) := by
  erw [invoke_bind,ReceiverIdealHost.hostRuntime_bind,bind_assoc,bind_assoc]
  apply compare_bind _ _ _ _ _ _ _ 0 hc ⟨hr,by omega⟩
  intro x t u v hp _
  obtain ⟨rfl,rfl⟩ := hp rfl
  exact h x t

/-- Recover the concrete new bank from this activation's response. -/
def next (sid : Sid) (g : SetupState P Sid) (mem : ReceiverCore.Memory P)
    (m : FS.Message P) (out : ReceiverCore.Memory P) : SetupState P Sid :=
  if allowance mem m = 0 then g else
    match out.programmed with
    | none => g
    | some p => (g.program (.component (⟨sid, none⟩ : Position Sid 2)) (write (p,mem.h))).2

omit [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt] in
private theorem invoke_pure (sid : Sid) (k : ℕ) (e : Empty ↪ V) (a : α)
    (ot : BatchState P) (g : SetupState P Sid) :
    invoke sid k e (pure a) ot g = pure (a,ot,g) := by
  unfold invoke hostRuntime
  erw [ProbOracleComp.simulate_pure,Machine.runFrom_pure]
  rfl

set_option maxHeartbeats 1500000 in
omit [Nonempty P.Salt] [Nonempty P.OutSalt] in
private theorem compare_process (sid : Sid) (k : ℕ) (e : Empty ↪ V)
    (encS : ProbComp P.EncCoins) (mem : ReceiverCore.Memory P) (m : FS.Message P)
    (ot : BatchState P) (g : SetupState P Sid) (old : Programmable.State P Sid)
    (hr : Related sid (allowance mem m) g old)
    (F : (Option (FS.Message P) × ReceiverCore.Memory P) × BatchState P × SetupState P Sid →
      ProbOracleComp (ClosedPorts (V ⊕ StockReg P Sid)) β) :
    (invoke sid k e (ReceiverRuntime.process sid encS mem m) ot g >>= F) =
      (ReceiverIdealHost.hostRuntime sid k e (ReceiverRuntime.process sid encS mem m) ot old >>=
        fun (x,t,_) => F (x,t,next sid g mem m x.2)) := by
  by_cases hz : allowance mem m = 0
  · apply compare_bind _ _ _ _ _ _ _ _ (process_budget sid encS mem m) hr
    intro x t u v h _
    rw [(h hz).1]
    simp [next,hz]
  obtain ⟨K,rfl,hp⟩ : ∃ K, m = .keys K ∧ mem.phase = .wait1 := by
    cases m <;> simp [allowance] at hz ⊢
    exact hz
  obtain ⟨hf,hu,_⟩ := hr.2 (by omega)
  rw [ReceiverRuntime.process_keys sid encS mem K hp]
  apply passive_bind _ _ _ _ _ _ _ _ (readFirst_cost .install sid K) hr.1
  intro d o
  apply passive_bind _ _ _ _ _ _ _ _ (readChallenge_cost .install sid (d,mem.h)) hr.1
  intro ρ p
  apply passive_bind _ _ _ _ _ _ _ _ (ProbOracleComp.isCostBounded_sample (callCost .install) _) hr.1
  intro opp t
  have hc := f4_cost .install sid encS mem K ρ opp
  rw [Charge.read,zero_mul] at hc
  apply passive_bind _ _ _ _ _ _ _ _ hc hr.1
  intro f b
  erw [invoke_bind,ReceiverIdealHost.hostRuntime_bind,ReceiverIdealHost.hostRuntime_install]
  have hi : invoke sid k e (ReceiverRuntime.install (f.1,mem.h)) b g =
      pure (true,b,(g.program (.component (⟨sid, none⟩ : Position Sid 2)) (write (f.1,mem.h))).2) := by
    unfold invoke
    rw [redirect_install,hostRuntime_install]
    rfl
  rw [hi,Programmable.installFresh_success _ _ _ hf hu]
  simp only [pure_bind,ite_true,invoke_pure,ReceiverIdealHost.hostRuntime_pure,
    next,allowance,hp,ReceiverWriteSource.afterF4_programmed]
  rfl

open ReceiverIdeal (Data classical)
open ReceiverIdealSteps (valid setupOf)

omit [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt] in
omit [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] in
private theorem ready (sid : Sid) (T : Sid → FixedTables.Tables P) (s : Data P)
    (g : SetupState P Sid) (m : FS.Message P)
    (h : valid s) (ht : g.lookup = readTables (setupOf T sid s.1.core).tables) :
    Related sid (allowance s.1.core m) g (setupOf T sid s.1.core) := by
  refine ⟨ht, fun hpos => ?_⟩
  cases m <;> simp only [allowance] at hpos ⊢
  · split at hpos
    · rw [ReceiverIdealSteps.setupOf_initial T sid s.1.core (h (by assumption))]
      simp [*]
    · omega
  all_goals omega

def update (sid : Sid) (g : SetupState P Sid) (s : ReceiverRuntime.Memory P)
    (q : ReceiverRuntime.Schedule P) (t : ReceiverRuntime.Memory P) : SetupState P Sid :=
  match q with
  | .read _ => g
  | .deliver i => if i = 0 then s.inbox.elim g (fun m => next sid g s.core m t.core) else g
  | .inject i m => if i = 1 then next sid g s.core m t.core else g

omit [Nonempty P.Salt] [Nonempty P.OutSalt] in
private theorem step_map (sid : Sid) (k : ℕ) (e : Empty ↪ V) (encS : ProbComp P.EncCoins)
    (s : Data P) (g : SetupState P Sid) (T : Sid → FixedTables.Tables P)
    (q : ReceiverRuntime.Schedule P) (hv : valid s)
    (ht : g.lookup = readTables (setupOf T sid s.1.core).tables) :
    invoke sid k e (ReceiverRuntime.step sid encS q s.1) s.2 g =
      (fun (x,t,_) => (x,t,update sid g s.1 q x.2)) <$>
        ReceiverIdealHost.hostRuntime sid k e (ReceiverRuntime.step sid encS q s.1)
          s.2 (setupOf T sid s.1.core) := by
  have hm (m : FS.Message P) (f : ReceiverCore.Memory P → ReceiverRuntime.Memory P)
      (hf : ∀ c, (f c).core = c) :
      invoke sid k e (Prod.map id f <$> ReceiverRuntime.process sid encS s.1.core m) s.2 g =
        (fun (x,t,_) => (x,t,next sid g s.1.core m x.2.core)) <$>
          ReceiverIdealHost.hostRuntime sid k e
            (Prod.map id f <$> ReceiverRuntime.process sid encS s.1.core m)
            s.2 (setupOf T sid s.1.core) := by
    rw [map_eq_pure_bind,invoke_bind,ReceiverIdealHost.hostRuntime_bind,
      compare_process sid k e encS _ m s.2 g _ (ready sid T s g m hv ht),map_bind]
    apply bind_congr
    rintro ⟨⟨x,c⟩,t,v⟩
    simp only [invoke_pure,ReceiverIdealHost.hostRuntime_pure,map_pure,Prod.map_apply,hf]
  cases q with
  | read => simp only [ReceiverRuntime.step,invoke_pure,ReceiverIdealHost.hostRuntime_pure,map_pure,update]
  | deliver i =>
    by_cases hi : i = 0
    · cases hx : s.1.inbox <;> simp only [ReceiverRuntime.step,update,hi,ite_true,hx,
        invoke_pure,ReceiverIdealHost.hostRuntime_pure,map_pure,Option.elim]
      exact hm _ _ (fun _ => rfl)
    · simp [ReceiverRuntime.step,hi,invoke_pure,ReceiverIdealHost.hostRuntime_pure,update]
  | inject i m =>
    by_cases hi : i = 1
    · simp only [ReceiverRuntime.step,update,hi,ite_true]
      exact hm m _ (fun _ => rfl)
    · simp [ReceiverRuntime.step,hi,invoke_pure,ReceiverIdealHost.hostRuntime_pure,update]

open AuthReceiverReplayLegacy (OldIdealState idealStep idealBank)
open AuthReceiverReplayCaller (Command liftStep)
open AuthReceiverReplay (Bank)

/-- Only the target slice of the immutable bank is needed for the receiver invariant. -/
def ok (sid : Sid) (x : OldIdealState P Sid × Bank P Sid) : Prop :=
  valid x.1.1 ∧ unpack x.2.lookup sid = (setupOf x.1.2 sid x.1.1.1.core).tables sid

/-- Erase the original table retained as proof state. -/
def repr (x : OldIdealState P Sid × Bank P Sid) : AuthenticatedIdealPrefix.State P Sid :=
  (x.1.1,x.2)

def advance (sid : Sid) (j : Command P) (s : OldIdealState P Sid) (g : Bank P Sid)
    (t : OldIdealState P Sid) : Bank P Sid :=
  match j with
  | .inr (.inr q) => update sid g s.1.1 q t.1.1
  | _ => g

def kernel (sid : Sid) (encS : ProbComp P.EncCoins) (j : Command P)
    (x : OldIdealState P Sid × Bank P Sid) :
    PMF (AuthReceiverReplayCaller.LocalR P j × OldIdealState P Sid × Bank P Sid) :=
  (liftStep (idealStep sid encS) j x.1).map fun (r,t) => (r,t,advance sid j x.1 x.2 t)

open AuthenticatedIdealPrefix (core)
open ReceiverRuntime (Schedule)

private theorem host_schedule (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ)
    (q : Schedule P) (e : Empty ↪ V) (m : ReceiverRuntime.Memory P) (ot : BatchState P)
    (g : SetupState P Sid) :
    ((((core sid encS k).host V).handle (.inr ⟨.inl (.inr (.inr q)), e⟩)).run ((m, ot), g)) =
      (fun ((v, m'), ot', g') => (Sum.inr v, ((m', ot'), g'))) <$>
        invoke sid k e (ReceiverRuntime.step sid encS q m) ot g := by
  erw [qgExecMachine_host_adv, QMachine.gLiftAdversary_handle_adv]
  have h :
      ((((Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.core sid encS)) k {1}).handle
        (.inr q)).run m) =
        (fun (r, m') => (Sum.inr r, m')) <$>
          ProbOracleComp.simulate (Quantum.GlobalPort.stamp (Access sid {1}))
            (ProbOracleComp.simulate (redirect sid {1}) (ReceiverRuntime.step sid encS q m)) := by
    change ProbOracleComp.simulate _ ((fun (r, m') => (Sum.inr r, m')) <$>
      ProbOracleComp.simulate (redirect sid {1}) (ReceiverRuntime.step sid encS q m)) = _
    erw [ProbOracleComp.simulate_map]
    rfl
  erw [h,ProbOracleComp.simulate_map]
  unfold invoke hostRuntime
  erw [ProbOracleComp.simulate_simulate (handler := Quantum.GlobalPort.stamp (Access sid {1}))]
  erw [Machine.runFrom_comp]
  repeat' erw [Machine.runFrom_map]
  have mm {A B C : Type} (f : A → B) (h : B → C)
      (p : ProbOracleComp (ClosedPorts (V ⊕ StockReg P Sid)) A) :
      h <$> (f <$> p) = (fun x => h (f x)) <$> p := Functor.map_map _ _ _
  repeat' erw [mm]
  have hm {A B : Type} (p : ProbOracleComp (ClosedPorts (V ⊕ StockReg P Sid)) A)
      (f h : A → B) (he : f = h) : f <$> p = h <$> p := by rw [he]
  refine hm _ _ _ ?_
  funext ⟨⟨⟨_,_⟩,_⟩,_⟩
  rfl

variable {Ref : Type} [Wires V] [Fintype Ref] [DecidableEq Ref]
local notation "width" => GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P

/-- The full native closed schedule, with an arbitrary entangled caller register. -/
theorem closedSchedule (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ)
    (q : Schedule P) (e : Empty ↪ V) (s : Data P) (T : Sid → FixedTables.Tables P)
    (g : SetupState P Sid) (ρ : DeviceState (Wires.card V) Ref Unit)
    (hv : valid s) (ht : g.lookup = readTables (setupOf T sid s.1.core).tables) :
    QMachine.closedCall (core sid encS k) V Ref (.inr ⟨.inl (.inr (.inr q)), e⟩)
        ((s,g),zeroExtend ρ width) =
      (classical encS (T sid) q s).map (fun (r,t) =>
        (Sum.inr r,(t,update sid g s.1 q t.1),zeroExtend ρ width)) := by
  rcases s with ⟨m,ot⟩
  have he := ReceiverIdealSteps.schedule_match sid k e T encS (m,ot) q ρ hv
  unfold ReceiverIdealSteps.liftState at he
  erw [ReceiverIdealHost.stock_closed, ReceiverIdealHost.evalRuntime] at he
  unfold QMachine.closedCall
  erw [host_schedule sid encS k q e m ot g,
    step_map sid k e encS (m,ot) g T q hv ht,
    ProbOracleComp.runWith_map,ProbOracleComp.runWith_map, PMF.map_comp,PMF.map_comp]
  have h := congrArg (PMF.map (fun (r,(u,_),d) =>
    (Sum.inr (α := Option (OTOutput P.Output)) r,(u,update sid g m q u.1),d))) he
  simp only [PMF.map_comp] at h
  exact h

omit [DecidableEq Sid] [Nonempty P.Salt] [Nonempty P.OutSalt] in
open scoped Classical in
theorem schedule_budget (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverRuntime.Memory P) (q : ReceiverRuntime.Schedule P) :
    IsCostBounded (cost .install) (ReceiverRuntime.step sid encS q mem) (if mem.core.phase = .wait1 then 1 else 0) := by
  have h (m : FS.Message P) : IsCostBounded (cost .install)
      (ReceiverRuntime.process sid encS mem.core m) (if mem.core.phase = .wait1 then 1 else 0) := by
    apply (process_budget sid encS mem.core m).mono
    cases m <;> simp [allowance]
  cases q <;> simp only [ReceiverRuntime.step]
  · split
    · cases mem.inbox
      · exact .pure _ _
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (h _)
    · exact .pure _ _
  · split
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (h _)
    · exact .pure _ _
  · exact .pure _ _


omit [Nonempty P.Salt] [Nonempty P.OutSalt] in
omit [Wires V] in
private theorem lookup_map (sid : Sid) (k : ℕ) (e : Empty ↪ V) (encS : ProbComp P.EncCoins)
    (s : Data P) (g : SetupState P Sid) (T : Sid → FixedTables.Tables P)
    (q : ReceiverRuntime.Schedule P) (hv : valid s)
    (ht : g.lookup = readTables (setupOf T sid s.1.core).tables) :
    (fun (x,t,_) => ((x.2,t),(update sid g s.1 q x.2).lookup)) <$>
        ReceiverIdealHost.hostRuntime sid k e (ReceiverRuntime.step sid encS q s.1)
          s.2 (setupOf T sid s.1.core) =
    (fun (x,t,v) => ((x.2,t),readTables v.tables)) <$>
        ReceiverIdealHost.hostRuntime sid k e (ReceiverRuntime.step sid encS q s.1)
          s.2 (setupOf T sid s.1.core) := by
  have h := compare_bind sid k e _ s.2 g (setupOf T sid s.1.core) _
    (schedule_budget sid encS s.1 q) (by
      refine ⟨ht, ?_⟩
      split
      · rw [ReceiverIdealSteps.setupOf_initial T sid s.1.core (hv (by assumption))]
        exact fun _ => ⟨rfl,rfl,le_rfl⟩
      · omega)
    (fun (x,t,u) => pure ((x.2,t),u.lookup))
    (fun (x,t,v) => pure ((x.2,t),readTables v.tables))
    (by intro x t u v _ he; simp only [he])
  rw [step_map sid k e encS s g T q hv ht,bind_map_left] at h
  rw [map_eq_pure_bind,map_eq_pure_bind]
  exact h

/-- On every supported successor the native programmable state realizes
the receiver's logical table, including all non-target sessions. -/
theorem lookup_update (sid : Sid) (encS : ProbComp P.EncCoins) (s : Data P)
    (g : SetupState P Sid) (T : Sid → FixedTables.Tables P) (q : Schedule P)
    (hv : valid s) (ht : g.lookup = readTables (setupOf T sid s.1.core).tables)
    (r : Option (FS.Message P)) (t : Data P)
    (hy : (r,t) ∈ (classical encS (T sid) q s).support) :
    (update sid g s.1 q t.1).lookup = readTables (setupOf T sid t.1.core).tables := by
  let e := Function.Embedding.refl Empty
  let ρ : DeviceState (Wires.card Empty) Unit Unit := basis (fun _ => false)
  let D := ReceiverIdealHost.evalRuntime sid 0 e (ReceiverRuntime.step sid encS q s.1)
    s.2 (setupOf T sid s.1.core) (zeroExtend ρ width)
  have h : D.map (fun ((x,v,_),_) => ((x.2,v),(update sid g s.1 q x.2).lookup)) =
      D.map (fun ((x,v,w),_) => ((x.2,v),readTables w.tables)) := by
    have hl := congrArg (fun Y => (ProbOracleComp.runWith (closedHandler (Empty ⊕ StockReg P Sid))
      Y (zeroExtend ρ width)).map Prod.fst) (lookup_map sid 0 e encS s g T q hv ht)
    simp only [ProbOracleComp.runWith_map, PMF.map_comp] at hl
    exact hl
  have he := ReceiverIdealSteps.schedule_match sid 0 e T encS s q ρ hv
  unfold ReceiverIdealSteps.liftState at he
  erw [ReceiverIdealHost.stock_closed] at he
  have hd : D.map (fun (((v,m'),ot',g'),_) => (v,(m',ot'),g')) =
      (classical encS (T sid) q s).map (fun (v,y) => (v,y,setupOf T sid y.1.core)) := by
    have hm := congrArg (PMF.map (fun (v,z,_) => (v,z))) he
    simp only [PMF.map_comp] at hm
    exact hm
  have hm : (classical encS (T sid) q s).map (fun (_,y) => (y,(update sid g s.1 q y.1).lookup)) =
      (classical encS (T sid) q s).map (fun (_,y) => (y,readTables (setupOf T sid y.1.core).tables)) := by
    have hl := congrArg (PMF.map (fun (_,y,_) => (y,(update sid g s.1 q y.1).lookup))) hd
    have hr := congrArg (PMF.map (fun (_,y,w) => (y,readTables w.tables))) hd
    simp only [PMF.map_comp] at hl hr
    exact hl.symm.trans (h.trans hr)
  have hx : (t,(update sid g s.1 q t.1).lookup) ∈
      ((classical encS (T sid) q s).map (fun (_,y) => (y,(update sid g s.1 q y.1).lookup))).support :=
    (PMF.mem_support_map_iff ..).mpr ⟨(r,t),hy,rfl⟩
  rw [hm] at hx
  obtain ⟨⟨_,t'⟩,_,heq⟩ := (PMF.mem_support_map_iff ..).mp hx
  have hst : t' = t := congrArg Prod.fst heq
  subst t'
  exact (congrArg Prod.snd heq).symm

end EchoOT.BatchOT.Global.AuthNativeReceiver
