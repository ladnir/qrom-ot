import QromOT.Efficiency.Honest.FallbackRun
import QromOT.Global.Authenticated.Honest.NativeReplay

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTFallbackRun

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq AuthenticatedLayout Programmable HonestQPTFallback
open ReceiverReal
open AuthReceiverReplay AuthReceiverReplayMatch

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

-- Keep the machine abstract while reducing its initial distribution. In particular,
-- the bind and the state projection need no unfolding of the authenticated router.
private theorem run_native_init {W Ref O J τ ι α : Type} [Wires W] [Wires O]
    [Fintype Ref] [DecidableEq Ref] {L R : J → Type}
    (M : NativeMachine P Sid O L R) (encode : τ × Bank P Sid → M.State)
    (step : ∀ j, τ × Bank P Sid → PMF (R j × τ × Bank P Sid))
    (setup : SetupLaws M encode (fun _ => True))
    (law : ClassicalLaw (W := W) (Ref := Ref) M encode step (fun _ => True))
    (μ : PMF ι) (decode : ι → τ × Bank P Sid)
    (init : M.init.eval = μ.map (encode ∘ decode))
    (Y : ProbOracleComp (WidePorts P Sid W L R) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    M.run Y ρ = μ.bind fun s =>
      (ProbOracleComp.runWith (nativeHandler step) Y (decode s, ρ)).map Prod.fst := by
  rw [QMachine.run_eq_closedCall, init, PMF.bind_map]
  apply congrArg (PMF.bind μ)
  funext s
  exact (runFrom_native M encode setup step law (fun _ _ _ _ _ _ => trivial)
    Y (decode s) ρ trivial).symm

variable
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private theorem allCases (C : Finset (Fin 2)) : C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ :=
  (show ∀ C : Finset (Fin 2), C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ by decide) C

set_option maxHeartbeats 1600000 in
private theorem handle_party (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (d : P.Table) (k : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P)
    (u : AuthenticatedReal.LocalState sid encS keyS k C) (g : Bank P Sid) :
    (((stock sid encS keyS d k C).handle (.inl (.inl (i,x)))).run (((),u),g)) =
      let r := AuthenticatedReal.partyKernel sid encS keyS k C i x u
      pure (r.1, (((),r.2),g)) := by
  rcases allCases C with rfl | rfl | rfl | rfl <;> fin_cases i <;> rfl

set_option maxHeartbeats 1600000 in
private theorem handle_routed_input (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (d : P.Table) (k : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P)
    (u : AuthenticatedReal.LocalState sid encS keyS k C) (g : Bank P Sid) :
    (((stock sid encS keyS d k C).handle (.inl (.inr (.inl (i,x))))).run (((),u),g)) =
      pure (.inl none, (((),u),g)) := by
  rcases allCases C with rfl | rfl | rfl | rfl <;> fin_cases i <;> rfl


def commonStep (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table)
    (k : ℕ) (C : Finset (Fin 2)) : ∀ j : AuthenticatedReal.ReplayCommand P,
      AuthenticatedReal.LocalState sid encS keyS k C × Bank P Sid →
      PMF (AuthenticatedReal.ReplayReply P j × AuthenticatedReal.LocalState sid encS keyS k C × Bank P Sid)
  | .inl (i,x), (u,g) =>
    let out := AuthenticatedReal.partyKernel sid encS keyS k C i x u
    PMF.pure (out.1,out.2,g)
  | .inr (.inl _), (u,g) => PMF.pure (.inl none,u,g)
  | .inr (.inr q), (u,g) =>
    (ProbOracleComp.runWith (realAlgebraic sid (AuthenticatedLayout.unpack g.lookup))
      (scheduleCode sid encS keyS k C d q u) ()).map (fun ((r,u'),_) => (.inr r,u',g))

private abbrev repr (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (d : P.Table) (k : ℕ) (C : Finset (Fin 2)) :
    AuthenticatedReal.LocalState sid encS keyS k C × Bank P Sid → (stock sid encS keyS d k C).State :=
  fun (u,g) => (((),u),g)

private theorem setupLaws (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (d : P.Table) (k : ℕ) (C : Finset (Fin 2)) :
    SetupLaws (stock sid encS keyS d k C) (repr sid encS keyS d k C) (fun _ => True) := by
  let adv := Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.relay P sid)
  refine ⟨?_, ?_, fun _ _ _ _ _ => trivial⟩
  · intro c u g _
    simpa only [repr, id_eq, bankAnswer, answer_lookup] using
      AuthenticatedSetupSteps.handle_eval (bound sid encS keyS d) adv k C c ((),u) g
  · intro c w u g _
    exact AuthenticatedSetupSteps.handle_program (bound sid encS keyS d) adv k C c w ((),u) g

-- Express the command law with the physical state and register types explicit.
-- This keeps dispatch independent of the choice of default table.
private theorem closed_step {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table)
    (k : ℕ) (C : Finset (Fin 2)) (j : AuthenticatedReal.ReplayCommand P) (e : ReplayL P k j ↪ W)
    (u : AuthenticatedReal.LocalState sid encS keyS k C) (g : Bank P Sid)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    let r := Wires.card (ReceiverReal.StockReg P Sid)
    (stock sid encS keyS d k C).closedCall W Ref (.inr ⟨.inl j,e⟩)
      ((((),u),g),zeroExtend ρ r) =
      (commonStep sid encS keyS d k C j (u,g)).map
        (fun (v,u',g') => (v,(((),u'),g'),zeroExtend ρ r)) := by
  dsimp only
  rcases j with ⟨i,x⟩ | (⟨i,x⟩ | q)
  · erw [QMachine.closedCall_inr, handle_party, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [commonStep, PMF.pure_map]
  · erw [QMachine.closedCall_inr, handle_routed_input, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    simp only [commonStep, PMF.pure_map]
  · simp only [commonStep, PMF.map_comp]
    exact closed_kernel sid encS keyS d k C q e u g ρ

private theorem commonStep_eq (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (d d' : P.Table) (k : ℕ) (C : Finset (Fin 2)) (r : RecvCoins P) :
    commonStep sid encS keyS d k C = commonStep sid encS keyS d' k C := by
  funext j ⟨u,g⟩
  rcases j with ⟨i,x⟩ | (⟨i,x⟩ | q)
  · rfl
  · rfl
  · simp only [commonStep]
    rw [schedule_fallback_irrel sid encS keyS k C q u (AuthenticatedLayout.unpack g.lookup) r d d']

private theorem stock_replay {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table)
    (k : ℕ) (C : Finset (Fin 2))
    (Y : ProbOracleComp (WidePorts P Sid W (ReplayL P k) (AuthenticatedReal.ReplayReply P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (stock sid encS keyS d k C).run Y ρ =
      (stock sid encS keyS d k C).init.eval.bind fun s =>
        (ProbOracleComp.runWith (nativeHandler (commonStep sid encS keyS d k C))
          Y ((s.1.2, s.2), ρ)).map Prod.fst := by
  have law : ClassicalLaw (W := W) (Ref := Ref) (stock sid encS keyS d k C)
      (repr sid encS keyS d k C) (commonStep sid encS keyS d k C) (fun _ => True) := by
    intro j e u g σ _
    exact closed_step sid encS keyS d k C j e u g σ
  exact run_native_init (stock sid encS keyS d k C)
    (repr sid encS keyS d k C) (commonStep sid encS keyS d k C)
    (setupLaws sid encS keyS d k C) law (stock sid encS keyS d k C).init.eval
    (fun s => (s.1.2, s.2)) (PMF.map_id _).symm Y ρ

set_option maxHeartbeats 6000000 in
/-- The complete initialized native execution is insensitive to the
default table used by the real endpoint. -/
theorem stock_run_pair {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d d' : P.Table)
    (k : ℕ) (C : Finset (Fin 2)) (r : RecvCoins P)
    (Y : ProbOracleComp (WidePorts P Sid W (ReplayL P k) (AuthenticatedReal.ReplayReply P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (stock sid encS keyS d k C).run Y ρ = (stock sid encS keyS d' k C).run Y ρ := by
  rw [stock_replay, stock_replay, commonStep_eq sid encS keyS d d' k C r]
  -- The fallback changes only the command handler. Project out the common
  -- initial distribution before comparing the two executions.
  simp only [stock, qgExecMachine, QMachine.comp, QMachine.shareRight, QMachine.routeCorrupt,
    bound, Quantum.GlobalPort.bindTarget, Quantum.GlobalPort.bindPort,
    Quantum.GlobalPort.simulatePorts, rawProtocol]

theorem stock_run {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table)
    (k : ℕ) (C : Finset (Fin 2)) (r : RecvCoins P)
    (Y : ProbOracleComp (WidePorts P Sid W (ReplayL P k) (AuthenticatedReal.ReplayReply P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (stock sid encS keyS d k C).run Y ρ = (AuthenticatedReal.stock sid encS keyS k C).run Y ρ := by
  have h := stock_run_pair sid encS keyS d (Classical.choice ‹Nonempty P.Table›) k C r Y ρ
  exact h.trans (congrArg (fun π => (qgExecMachine (nativeSetup P Sid) (Quantum.GlobalPort.bindTarget π)
    (Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.relay P sid)) k C).run Y ρ) (raw_original sid encS keyS))


open Cslib.Crypto.Protocols.UC.GlobalPort (Inside outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open ReceiverRuntime (Schedule)

/-- Full authenticated execution is unchanged by the explicit default, for
arbitrary scoped adversary and environment and every static corruption. -/
theorem exec_eq {AQ AR : Type} {LA : ℕ → AQ → Type}
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table)
    (r : RecvCoins P)
    (A : Quantum.GlobalPort.ScopedAdv 2 (held sid 2) Position.party
      (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P)) AQ AR
      (AuthenticatedLayout.SetupL P Sid) (SetupR P) (ReceiverReal.PL P) (ReceiverReal.NL P) LA)
    (C : Finset (Fin 2))
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) AQ AR
      (fun k => Inside (outside (held sid 2) Position.party C) (AuthenticatedLayout.SetupL P Sid k))
      (Inside (outside (held sid 2) Position.party C) (SetupR P)) (ReceiverReal.PL P) LA)
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (nativeSetup P Sid) (HonestQPTFallback.protocol sid encS keyS d) A C Z k z =
      Quantum.GlobalPort.exec (nativeSetup P Sid) (CertifiedReal.protocol sid encS keyS) A C Z k z := by
  rw [show CertifiedReal.protocol sid encS keyS = CertifiedRealExec.lowerProtocol (AuthenticatedReal.protocol sid encS keyS) from rfl]
  rw [CertifiedRealExec.exec_eq (rawProtocol sid encS keyS d) (nativeSetup P Sid) A C Z k z,
    CertifiedRealExec.exec_eq (AuthenticatedReal.protocol sid encS keyS) (nativeSetup P Sid) A C Z k z]
  rw [AuthenticatedAbsorb.exec_eq_dummy (nativeSetup P Sid) (rawProtocol sid encS keyS d) A C Z k z,
    AuthenticatedAbsorb.exec_eq_dummy (nativeSetup P Sid) (AuthenticatedReal.protocol sid encS keyS) A C Z k z]
  let Z' := AuthenticatedAbsorb.scopedJoint A C Z
  let Y := Quantum.GlobalPort.bindEnv (LG := AuthenticatedLayout.SetupL P Sid) (B := SetupR P)
    (outside (held sid 2) Position.party C) Z'
  exact stock_run sid encS keyS d k C r (Y k z) (Y.init k z)


end QromOT.BatchOT.Global.HonestQPTFallbackRun
