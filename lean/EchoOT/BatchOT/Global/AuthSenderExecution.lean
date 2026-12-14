import EchoOT.BatchOT.Global.AuthSenderReplay
import EchoOT.BatchOT.Global.AuthReceiverReplayNative
import EchoOT.BatchOT.Global.AuthenticatedSetupSteps

/-! Initialized execution of the corrupt-sender simulator with authenticated replay. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.AuthSender

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq CorruptSender AuthenticatedLayout
open AuthReceiverReplay AuthReceiverReplayMatch AuthReceiverReplayCaller

variable {P : Params} {Sid V Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires V] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

omit [DecidableEq Sid] [Nonempty P.OutSeed] in
theorem replayInit_invariant (s : Sid) (keyS : ProbComp P.KeyCoins) (x : OldState P Sid)
    (hx : x ∈ (replayInit keyS).eval.support) : Invariant s x x.1 := by
  simp only [replayInit, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hx
  obtain ⟨_,_,_,_,_,_,rfl⟩ := hx
  exact ⟨rfl, fun _ => ⟨rfl,rfl⟩⟩

/-- All native activations, including direct public evaluations and foreign
writes, agree with the detached classical sender scheduling kernel. -/
theorem run_native_kernel {α : Type} (s : Sid) (keyS : ProbComp P.KeyCoins)
    (cfg : SimConfig P) (k : ℕ)
    (Y : ProbOracleComp (WidePorts P Sid V (LocalL P k) (LocalR P)) α)
    (ρ : DeviceState (Wires.card V) Ref Unit) :
    (stock s keyS cfg k).run Y ρ =
      (replayInit (Sid := Sid) keyS).eval.bind fun x =>
        (ProbOracleComp.runWith (nativeHandler (nativeStep s cfg)) Y
          ((x.1,replayBank x),ρ)).map Prod.fst := by
  let M := stock s keyS cfg k
  let repr : Local P × Bank P Sid → M.State := id
  let adv := Quantum.GlobalPort.routeAccess (core s keyS cfg)
  have setup : SetupLaws M repr (fun _ => True) := by
    refine ⟨?_, ?_, fun _ _ _ _ _ => trivial⟩
    · intro c u g _
      simpa only [M, repr, id_eq, bankAnswer, answer_lookup] using
        AuthenticatedSetupSteps.handle_eval (AuthenticatedForward.boundProtocol s) adv k {0} c u g
    · intro c w u g _
      exact AuthenticatedSetupSteps.handle_program (AuthenticatedForward.boundProtocol s) adv k {0} c w u g
  have hClassical : ClassicalLaw (W := V) (Ref := Ref) M repr (nativeStep s cfg) (fun _ => True) := by
    intro j e u g ρ _
    exact closedClassical s keyS cfg k j e u.1 u.2 g ρ
  rw [QMachine.run_eq_closedCall, stockInit_replay, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext x
  exact (runFrom_native M repr setup _ hClassical (fun _ _ _ _ _ _ => trivial) Y
    (x.1,replayBank x) ρ trivial).symm

/-- The actual native ideal execution equals the legacy sender kernel
against the compiled caller, preserving the original joint advice. -/
theorem stock_replay {AQ AR : Type} {LA : ℕ → AQ → Type} (s : Sid)
    (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA)
    (k : ℕ) (z : List Bool) :
    let E := environment s {0} A Z
    let Y := AuthenticatedAbsorb.joint A {0} Z
    (stock s keyS cfg k).run (Y k z) (Y.init k z) =
      (replayInit (Sid := Sid) keyS).eval.bind fun x =>
        (ProbOracleComp.runWith (oldHandler (bankAnswer ∘ replayBank) (historicalStep s cfg))
          (E k z) (x,E.init k z)).map Prod.fst := by
  dsimp only
  rw [run_native_kernel]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro x hx
  exact (environment_run s {0} A Z k z (idealCoupling s cfg) x x.1 (replayBank x)
    (replayInit_invariant s keyS x hx) (agrees_empty _ _)).symm


end EchoOT.BatchOT.Global.AuthSender
