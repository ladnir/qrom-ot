import EchoOT.BatchOT.Global.SenderPrefix
import EchoOT.BatchOT.Global.ReceiverRuntimeHybrid

/-! # Delayed first-flight programming in the native corrupt-sender ideal execution -/
noncomputable section
namespace EchoOT.BatchOT.Global.SenderRuntimeHybrid
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable GlobalLayout CorruptSender
open ReceiverRuntime (Schedule)
open SenderRuntime
open ReceiverActivation (PublicGate publicView publicView_run cost machine)
open SenderPrefix (PrefixSteps distance)
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

abbrev StockReg (P : Params) (Sid : Type) [Session Sid] := (ReceiverRuntime.Reg P Sid ⊕ Empty) ⊕ Empty
abbrev StockState (P : Params) (Sid : Type) := (SenderRuntime.Memory P × BatchState P) × State P Sid

abbrev stock (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ) :=
  qgExecMachine (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
    (SetupPorts.liftAdversary (ControlL := fun _ => ControlLend P Sid) (ControlSpec := ControlSpec P Sid)
      (SenderRuntime.simulator sid keyS cfg)) κ ({0} : Finset (Fin 2))

/-- Direct public setup calls touch only the caller's lent quantum register. -/
theorem stock_public (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    (s : StockState P Sid) :
    (((stock sid keyS cfg κ).handle (.inr (.inl .eval))).run s) = (do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (answer (layout P Sid) s.2))
      pure ((),s)) := by
  rcases s with ⟨⟨mem,ot⟩,g⟩
  rfl

/-- Ordinary party activations retain the router's honest/corrupt distinction. -/
theorem stock_party (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    (i : Fin 2) (x : BatchInput P) (s : StockState P Sid) :
    (((stock sid keyS cfg κ).handle (.inl (.inl (i,x)))).run s) =
      if i ∈ ({0} : Finset (Fin 2)) then pure (none,s)
      else let y := inputStep i x s.1.2
           pure (y.1,((s.1.1,y.2),s.2)) := by
  rcases s with ⟨⟨mem,ot⟩,g⟩
  rcases fin_two_cases i with rfl|rfl <;> rfl



def trigger : Schedule P → Bool
  | .deliver i => i = 1
  | _ => false

def quiet : Schedule P → Memory P → Option (FS.Message P) × Memory P
  | .read i,s => (if i = 0 then s.fromSender else s.fromReceiver,s)
  | .inject i m,s => (none,if i = 0 then {s with fromSender := some m} else s)
  | .deliver _,s => (none,s)

omit [DecidableEq Sid] in
theorem quiet_step (sid : Sid) (cfg : SimConfig P) (q : Schedule P) (s : Memory P)
    (hp : s.phase = .start) (hq : trigger q = false) :
    step sid cfg q s = pure (quiet q s) := by
  cases q with
  | read => rfl
  | deliver i =>
    simp only [trigger,decide_eq_false_iff_not] at hq
    simp [step,quiet,hq]
  | inject i m =>
    by_cases hi : i = 0
    · simp [step,quiet,hi,recv,hp]
    · simp [step,quiet,hi]

theorem stock_quiet (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    (q : Schedule P) (s : StockState P Sid) (hp : s.1.1.phase = .start) (hq : trigger q = false) :
    (((stock sid keyS cfg κ).handle (.inl (.inr q))).run s) =
      let y := quiet q s.1.1
      pure (y.1,((y.2,s.1.2),s.2)) := by
  rcases s with ⟨⟨mem,ot⟩,g⟩
  unfold stock qgExecMachine
  erw [QMachine.comp_handle_run_below, QMachine.comp_handle_run_below, QMachine.gLiftAdversary_handle_adv]
  have h :
      (((SetupPorts.liftAdversary (ControlL := fun _ => ControlLend P Sid)
        (ControlSpec := ControlSpec P Sid) (SenderRuntime.simulator sid keyS cfg)) κ {0}).handle q).run mem =
        pure (quiet q mem) := by
    change ProbOracleComp.simulate _ (step sid cfg q mem) = _
    erw [quiet_step sid cfg q mem hp hq]
    rfl
  erw [h]
  rfl

abbrev core (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ) :=
  publicView (stock sid keyS cfg κ)

def family (mem : Memory P) (ot : BatchState P) (g : State P Sid)
    (n : FirstNonce P) : StockState P Sid := (({mem with n},ot),g)

def allowed (f : FirstNonce P → StockState P Sid) (g : State P Sid) : Prop :=
  ∃ mem ot, mem.phase = .start ∧ f = family mem ot g

def stop : ((Fin 2 × BatchInput P) ⊕ Schedule P) → StockState P Sid → Bool
  | .inl _,_ => false
  | .inr q,_ => trigger q

theorem prefix_steps (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ) :
    PrefixSteps (core sid keyS cfg κ) allowed stop := by
  intro f g hf i
  obtain ⟨mem,ot,hw,rfl⟩ := hf
  rcases i with ⟨i,x⟩ | q
  · right
    by_cases h : i ∈ ({0} : Finset (Fin 2))
    · refine ⟨none,family mem ot g,⟨mem,ot,hw,rfl⟩,fun n => ⟨rfl,?_⟩⟩
      exact (stock_party sid keyS cfg κ i x _).trans (by simp only [h,ite_true]; rfl)
    · refine ⟨(inputStep i x ot).1,family mem (inputStep i x ot).2 g,
        ⟨mem,_,hw,rfl⟩,fun n => ⟨rfl,?_⟩⟩
      exact (stock_party sid keyS cfg κ i x _).trans (by simp only [h,ite_false]; rfl)
  · cases h : trigger q with
    | true => exact Or.inl fun _ => h
    | false =>
      right
      have stay : (quiet q mem).2.phase = .start := by
        cases q <;> simp [quiet,hw]; split <;> first | exact hw | rfl
      refine ⟨(quiet q mem).1,family (quiet q mem).2 ot g,⟨_,_,stay,rfl⟩,fun n => ⟨h,?_⟩⟩
      change (((stock sid keyS cfg κ).handle (.inl (.inr q))).run _) = _
      rw [stock_quiet sid keyS cfg κ q _ hw h]
      cases q with
      | read => rfl
      | deliver => rfl
      | inject i m => by_cases hi : i = 0 <;> simp [quiet,family,hi] <;> rfl

structure Draw (P : Params) (Sid : Type) where
  bank : Sid → FixedTables.Tables P
  k : P.Row × ZMod 2 → P.KeyCoins

def sample (keyS : ProbComp P.KeyCoins) : ProbComp (Draw P Sid) := do
  let bank ← independentTables P Sid
  let k ← samplePi keyS
  return ⟨bank,k⟩

def start (d : Draw P Sid) (n : FirstNonce P) : StockState P Sid :=
  (({n,k := d.k},{}),{tables := d.bank})

def keys (sid : Sid) (d : Draw P Sid) : SenderPrefix.Keys P :=
  fun _ => Sender.SimS.honestKeys (d.bank sid).main d.k

theorem init_law (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ) :
    (core sid keyS cfg κ).init.eval = (sample (Sid := Sid) keyS).eval.bind fun d =>
      (Cslib.Probability.PMF.uniformOfFintype (FirstNonce P)).map (start d) := by
  change (stock sid keyS cfg κ).init.eval = _
  erw [qgExecMachine_init]
  change ((do
    let g ← (fun t => ({tables := t} : State P Sid)) <$> independentTables P Sid
    let ot ← pure ({} : BatchState P)
    let mem ← (do let n ← ProbComp.uniform (FirstNonce P)
                  let k ← samplePi keyS
                  return ({n,k} : Memory P))
    return ((mem,ot),g)) : ProbComp (StockState P Sid)).eval = _
  simp only [sample,ProbComp.eval_map,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,
    PMF.pure_bind,PMF.bind_bind,PMF.map,Function.comp_def]
  apply congrArg (PMF.bind _)
  funext g
  rw [PMF.bind_comm]
  rfl

abbrev Env := ReceiverRuntimeHybrid.Env

def shadowGame (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (Z : Env P Sid) (κ : ℕ) (z : List Bool) : PMF Bool :=
  let M := core sid keyS cfg κ
  let init := do
    let d ← sample keyS
    let n ← ProbComp.uniform (FirstNonce P)
    return SenderPrefix.shadow M (layout P Sid) sid {tables := d.bank} (keys sid d) (start d) n
  (machine M (layout P Sid) Prod.snd stop init).run (Z κ z) (Z.init κ z)

/-- Retiming the first-flight H/F cells to the first receiver delivery at
the actual ideal OT endpoint costs at most Q·2√cover/√|nonce|. All coherent
queries from the environment, including ones mixing SIDs and domains, count
once in Q. The entire triggering activation and all later calls are shared. -/
theorem qgExec_firstFlight (sid : Sid) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (Z : Env P Sid) (κ : ℕ) (z : List Bool) (Q : ℕ)
    (hQ : OracleComp.IsCostBounded (portCost (cost (I := (Fin 2 × BatchInput P) ⊕ Schedule P))) (Z κ z) Q)
    (E : Set Bool) :
    |((shadowGame sid keyS cfg Z κ z).toOuterMeasure E).toReal -
      ((SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
        (SenderRuntime.simulator sid keyS cfg) {0} Z κ z).toOuterMeasure E).toReal| ≤
      Q * (2 * √(firstCover P)) / √(Fintype.card (FirstNonce P)) := by
  have he : (core sid keyS cfg κ).run (Z κ z) (Z.init κ z) =
      SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
        (SenderRuntime.simulator sid keyS cfg) {0} Z κ z :=
    (publicView_run (stock sid keyS cfg κ) (Z κ z) (Z.init κ z)).symm
  rw [← he]
  exact distance (core sid keyS cfg κ) (layout P Sid) sid Prod.snd stop allowed
    (fun _ _ h n => by obtain ⟨_,_,_,rfl⟩ := h; rfl)
    (prefix_steps sid keyS cfg κ) (stock_public sid keyS cfg κ) (sample keyS) start
    (fun d => {tables := d.bank}) (keys sid) (fun _ => rfl) (fun _ => rfl)
    (fun d => ⟨{n := Classical.choice inferInstance,k := d.k},{},rfl,rfl⟩)
    (init_law sid keyS cfg κ) (Z κ z) hQ (Z.init κ z) E

end EchoOT.BatchOT.Global.SenderRuntimeHybrid
