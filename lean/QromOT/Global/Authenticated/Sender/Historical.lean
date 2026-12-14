import QromOT.Global.Authenticated.Sender.Execution

/-! Exact closed transitions of the historical corrupt-sender controller. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace QromOT.BatchOT.Global.AuthSender

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact CorruptSender AuthenticatedLayout
open AuthReceiverReplay AuthReceiverReplayCaller
open Programmable GlobalLayout
open SenderRuntime (Memory)
open SenderSchedule (before schedule updateKeys)
open SenderIdealHost (evalRuntime evalRuntime_pure)
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid V Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires V] [Fintype Ref] [DecidableEq Ref] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
local notation "size" => addressBits P Sid + answerBits P

/-- The historical guarded write accepts every reachable first flight.
Its ordinary receive transitions use the same live-before-activation kernel. -/
theorem historical_eval_step (s : Sid) (k : ℕ) (e : Empty ↪ V)
    (cfg : SimConfig P) (q : Schedule P) (m : Memory P) (ot : BatchState P)
    (g : State P Sid) (ρ : DeviceState (Wires.card V) Ref Unit)
    (ready : before m = true → g.registered s = none ∧ g.spent s = false) :
    let post := historicalSetup s q m g
    evalRuntime s k e (SenderRuntime.step s cfg q m) ot g (zeroExtend ρ size) =
      (schedule cfg (post.tables s) m ot q).eval.map fun (r,ot') =>
        ((r,ot',post),zeroExtend ρ size) := by
  cases q with
  | read => simp [SenderRuntime.step, schedule, historicalSetup, requests, SenderRuntimeHybrid.trigger,
      evalRuntime_pure, ProbComp.eval_pure]
  | inject i msg =>
    by_cases hi : i = 0
    · simpa [SenderRuntime.step, schedule, hi, historicalSetup, requests, SenderRuntimeHybrid.trigger] using
        SenderRecvLaw.physical s k e g ρ cfg {m with fromSender := some msg} ot msg
    · simp [SenderRuntime.step, schedule, hi, historicalSetup, requests, SenderRuntimeHybrid.trigger,
        evalRuntime_pure, ProbComp.eval_pure]
  | deliver i =>
    by_cases hi : i = 1
    · cases hp : m.phase with
      | start =>
        obtain ⟨hf,hu⟩ := ready (by simp [before,hp])
        simpa [SenderRuntime.step, schedule, hi, hp, historicalSetup, requests,
          SenderRuntimeHybrid.trigger, before, SenderNonceEnergy.installed, updateKeys,
          ProbComp.eval_pure] using SenderActivations.first_eval s k e ot g ρ m hf hu
      | checking _ | waiting _ | done =>
        cases hm : m.fromSender <;>
          simp only [SenderRuntime.step, schedule, hi, ite_true, hp, hm, historicalSetup, requests,
            SenderRuntimeHybrid.trigger, decide_true, before, Bool.false_and, Bool.false_eq_true,
            ite_false, Nat.zero_ne_one, ProbComp.eval_pure, PMF.pure_map] <;>
          first
          | exact SenderRecvLaw.physical s k e g ρ cfg m ot _
          | exact evalRuntime_pure s k e _ ot g _
    · simp [SenderRuntime.step, schedule, hi, historicalSetup, requests, SenderRuntimeHybrid.trigger,
        evalRuntime_pure, ProbComp.eval_pure]

abbrev historicalMachine (s : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (k : ℕ) :=
  SenderRuntimeHybrid.core s keyS cfg k

def placeHistorical (x : AuthReceiverReplay.Runtime V Ref (OldState P Sid)) :
    OldState P Sid × DeviceState (Wires.card V + size) Ref Unit :=
  (x.1,zeroExtend x.2 size)

abbrev historicalClosed (s : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (k : ℕ) :=
  QMachine.closedCall (historicalMachine s keyS cfg k) V Ref

theorem historical_call (s : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (k : ℕ)
    (q : QOp V ⊕ (Σ a, Sum.elim (LegacyL P k) (PublicLend (addressBits P Sid) (answerBits P)) a ↪ V))
    (x : AuthReceiverReplay.Runtime V Ref (OldState P Sid)) (hi : Invariant s x.1 x.1.1) :
    (oldHandler (L := LegacyL P k) (bankAnswer ∘ replayBank) (historicalStep s cfg) q x).map
      (Prod.map id placeHistorical) = historicalClosed s keyS cfg k q (placeHistorical x) := by
  unfold historicalClosed
  rcases x with ⟨⟨⟨m,ot⟩,g⟩,ρ⟩
  rcases q with op | ⟨(⟨i,x⟩ | q) | ⟨⟩,e⟩
  · rw [QMachine.closedCall_inl]
    simp only [oldHandler, PMF.map_comp, placeHistorical, Function.comp_def, Prod.map_apply, id_eq]
    have h := closedHandler_zeroExtend (P := SenderRuntimeHybrid.StockReg P Sid) op ρ
    have hm := congrArg (PMF.map (fun (r,ρ') => (r,((m,ot),g),ρ'))) h
    simp only [PMF.map_comp, Function.comp_def] at hm
    exact hm
  · erw [QMachine.closedCall_inr]
    change _ = (ProbOracleComp.runWith (closedHandler _) (ProbOracleComp.simulate (wireMap (resolve e))
      (((SenderRuntimeHybrid.stock s keyS cfg k).handle (.inl (.inl (i,x)))).run ((m,ot),g)))
        (zeroExtend ρ size)).map _
    rw [SenderRuntimeHybrid.stock_party]
    fin_cases i <;> simp [oldHandler, historicalStep, placeHistorical,
      ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure]
  · have he := SenderIdealHost.stock_closed s keyS cfg k q e m ot g (zeroExtend ρ size)
    rw [historical_eval_step s k e cfg q m ot g ρ hi.2] at he
    change _ = QMachine.closedCall (SenderRuntimeHybrid.stock s keyS cfg k) V Ref
      (.inr ⟨.inl (.inr q),e⟩) (((m,ot),g),zeroExtend ρ size)
    rw [he]
    simp only [oldHandler,historicalStep, PMF.map_comp, placeHistorical, Function.comp_def,
      Prod.map_apply, id_eq]
  · erw [QMachine.closedCall_inr]
    change _ = (ProbOracleComp.runWith (closedHandler _) (ProbOracleComp.simulate (wireMap (resolve e))
      (((SenderRuntimeHybrid.stock s keyS cfg k).handle (.inr (.inl .eval))).run ((m,ot),g)))
        (zeroExtend ρ size)).map _
    rw [SenderRuntimeHybrid.stock_public]
    simp only [oldHandler, bankAnswer, replayBank, answer_native, WriteExecution.evalOn,
      PMF.pure_map, placeHistorical, Function.comp_def, Prod.map_apply, id_eq,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, ProbOracleComp.simulate_query,
      wireMap, QOp.map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      closedHandler_unitary, ProbOracleComp.runWith_pure, PMF.pure_bind]
    have hx : (Function.Embedding.inr : ReceiverRuntime.Reg P Sid ↪
        SenderRuntimeHybrid.StockReg P Sid ⊕ ReceiverRuntime.Reg P Sid).trans (resolve e) =
        e.trans (Function.Embedding.inl : V ↪ V ⊕ SenderRuntimeHybrid.StockReg P Sid) := by
      ext i
      rfl
    rw [hx, trans_inl_wiresEquiv, zeroExtend_evolve_place]
    rfl

omit [Nonempty P.Table] [Nonempty P.Seed] in
private theorem historical_keep (s : Sid) (cfg : SimConfig P) (k : ℕ)
    (q : QOp V ⊕ (Σ a, Sum.elim (LegacyL P k) (PublicLend (addressBits P Sid) (answerBits P)) a ↪ V))
    (x : AuthReceiverReplay.Runtime V Ref (OldState P Sid)) (hi : Invariant s x.1 x.1.1)
    (r : QPorts V (Sum.elim (LegacyL P k) (PublicLend (addressBits P Sid) (answerBits P)))
      (LegacyR P ⊕ₒ PublicSpec) q)
    (x' : AuthReceiverReplay.Runtime V Ref (OldState P Sid))
    (hm : (r,x') ∈ (oldHandler (L := LegacyL P k) (bankAnswer ∘ replayBank)
      (historicalStep s cfg) q x).support) : Invariant s x'.1 x'.1.1 := by
  rcases x with ⟨⟨⟨m,ot⟩,g⟩,ρ⟩
  rcases q with op | ⟨(⟨i,x⟩ | q) | ⟨⟩,e⟩
  · obtain ⟨⟨_,_⟩,_,he⟩ := (PMF.mem_support_map_iff ..).mp hm
    cases he
    exact hi
  · simp only [oldHandler, historicalStep, PMF.pure_map, PMF.mem_support_pure_iff] at hm
    cases hm
    exact ⟨rfl,hi.2⟩
  · simp only [oldHandler, historicalStep, PMF.map_comp] at hm
    obtain ⟨⟨⟨v,m'⟩,ot'⟩,hr,he⟩ := (PMF.mem_support_map_iff ..).mp hm
    cases he
    exact ⟨rfl, ready_after s cfg _ m ot q g hi.2 ((v,m'),ot') hr⟩
  · obtain he := (PMF.mem_support_pure_iff ..).mp hm
    cases he
    exact hi

theorem historical_runFrom {α : Type} (s : Sid) (keyS : ProbComp P.KeyCoins)
    (cfg : SimConfig P) (k : ℕ)
    (Y : ProbOracleComp (Ports P Sid V (LegacyL P k) (LegacyR P)) α)
    (x : AuthReceiverReplay.Runtime V Ref (OldState P Sid)) (hi : Invariant s x.1 x.1.1) :
    (ProbOracleComp.runWith (oldHandler (L := LegacyL P k) (bankAnswer ∘ replayBank)
      (historicalStep s cfg)) Y x).map Prod.fst =
    (ProbOracleComp.runWith (historicalClosed s keyS cfg k) Y (placeHistorical x)).map Prod.fst := by
  have h := ProbOracleComp.runWith_map_fst_simulation_of_invariant
    (oldHandler (L := LegacyL P k) (bankAnswer ∘ replayBank) (historicalStep s cfg))
    (historicalClosed s keyS cfg k) (PMF.pure ∘ placeHistorical)
    (fun x => Invariant s x.1 x.1.1) (historical_keep s cfg k)
    (fun q x hi => by
      simp only [Function.comp_def, PMF.pure_map, PMF.pure_bind]
      exact historical_call s keyS cfg k q x hi) Y x hi
  simpa only [Function.comp_def, PMF.pure_bind] using h

theorem historical_init (s : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (k : ℕ) :
    (historicalMachine s keyS cfg k).init.eval = (replayInit (Sid := Sid) keyS).eval := by
  change (SenderRuntimeHybrid.stock s keyS cfg k).init.eval = _
  erw [qgExecMachine_init]
  change ((do
    let g ← (fun t => ({tables := t} : State P Sid)) <$> independentTables P Sid
    let ot ← pure ({} : BatchState P)
    let mem ← (do let n ← ProbComp.uniform (FirstNonce P)
                  let k ← samplePi keyS
                  return ({n,k} : Memory P))
    return ((mem,ot),g)) : ProbComp (OldState P Sid)).eval = _
  simp only [replayInit, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.pure_bind, PMF.bind_bind, PMF.map, Function.comp_def]

theorem historical_run (s : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (k : ℕ)
    (E : ReceiverRuntimeHybrid.Env P Sid) (z : List Bool) :
    (historicalMachine s keyS cfg k).run (E k z) (E.init k z) =
      (replayInit (Sid := Sid) keyS).eval.bind fun x =>
        (ProbOracleComp.runWith (oldHandler (L := LegacyL P k) (bankAnswer ∘ replayBank)
          (historicalStep s cfg)) (E k z) (x,E.init k z)).map Prod.fst := by
  rw [QMachine.run_eq_closedCall, historical_init]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro x hx
  exact (historical_runFrom s keyS cfg k (E k z) (x,E.init k z)
    (replayInit_invariant s keyS x hx)).symm


end QromOT.BatchOT.Global.AuthSender
