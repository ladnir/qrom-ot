import QromOT.Global.Authenticated.Honest.InitReplay
import QromOT.Global.Authenticated.Honest.ReplaySteps
import QromOT.Global.Authenticated.SetupSteps
import QromOT.Global.Authenticated.Receiver.ReplayNative

/-! # Exact initialized native real and passive replay endpoints -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace QromOT.BatchOT.Global

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact Receiver.Rows AuthenticatedLayout
open AuthReceiverReplay AuthReceiverReplayMatch
open AuthenticatedReal (ReplayReply)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

namespace AuthenticatedReal

/-- The initialized native real execution agrees with the public endpoint
against the caller obtained by compiling authenticated foreign writes. -/
theorem stock_replay {α : Type} (sid : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (k : ℕ) (C : Finset (Fin 2))
    (Y : ProbOracleComp (WidePorts P Sid W (ReplayL P k) (ReplayReply P)) α)
    (hY : Y.QueriesSatisfy (permitted sid C)) (ρ : DeviceState (Wires.card W) Ref Unit) :
    (stock sid encS keyS k C).run Y ρ =
      (replayInit sid encS keyS).eval.bind fun s =>
        (ProbOracleComp.runWith (oldHandler (bankAnswer ∘ replayBank sid) (realOldStep C))
          (((machine (L := ReplayL P k) (R := ReplayReply P) sid).host W).link Y)
          (s,zeroExtend ρ (A P Sid + B P))).map Prod.fst := by
  let M := stock sid encS keyS k C
  let repr : LocalState sid encS keyS k C × Bank P Sid → M.State := fun (u,g) => (((),u),g)
  let adv := Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.relay P sid)
  have setup : SetupLaws M repr (fun _ => True) := by
    refine ⟨?_, ?_, fun _ _ _ _ _ => trivial⟩
    · intro c u g _
      simpa only [M, repr, id_eq, bankAnswer, answer_lookup] using
        AuthenticatedSetupSteps.handle_eval (bound sid encS keyS) adv k C c ((),u) g
    · intro c w u g _
      exact AuthenticatedSetupSteps.handle_program (bound sid encS keyS) adv k C c w ((),u) g
  have hClassical : ClassicalLaw (W := W) (Ref := Ref) M repr
      (realNativeStep sid encS keyS k C) (fun _ => True) := by
    intro j e u g ρ _
    exact closedClassical sid encS keyS k C j e u g ρ
  rw [QMachine.run_eq_closedCall, stockInit_replay, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext s
  exact (runFrom_native M repr setup _ hClassical (fun _ _ _ _ _ _ => trivial) Y
    (represent sid encS keyS k C s.1, replayBank sid s) ρ trivial).symm.trans
      (kernel_replay sid encS keyS k C Y hY s ρ).symm

end AuthenticatedReal

namespace AuthenticatedHonest

/-- The initialized native ideal execution agrees with the public passive
endpoint against the same caller compiler. -/
theorem stock_replay {α : Type} (sid : Sid) (encS : ProbComp P.EncCoins)
    (H : RowHiding P) (k : ℕ)
    (Y : ProbOracleComp (WidePorts P Sid W (ReplayL P k) (ReplayReply P)) α)
    (hY : Y.QueriesSatisfy (permitted sid ∅)) (ρ : DeviceState (Wires.card W) Ref Unit) :
    (stock sid encS H k).run Y ρ =
      (replayInit (Sid := Sid) encS H).eval.bind fun s =>
        (ProbOracleComp.runWith (oldHandler (bankAnswer ∘ passiveBank) oldStep)
          (((machine (L := ReplayL P k) (R := ReplayReply P) sid).host W).link Y)
          (oldInitial sid H s,zeroExtend ρ (A P Sid + B P))).map Prod.fst := by
  let M := stock sid encS H k
  let repr : (PassiveRuntime.Memory H × BatchState P) × Bank P Sid → M.State := id
  let adv := Quantum.GlobalPort.routeAccess (simulator sid encS H)
  have setup : SetupLaws M repr (fun _ => True) := by
    refine ⟨?_, ?_, fun _ _ _ _ _ => trivial⟩
    · intro c u g _
      simpa only [M, repr, id_eq, bankAnswer, answer_lookup] using
        AuthenticatedSetupSteps.handle_eval (AuthenticatedForward.boundProtocol sid) adv k ∅ c u g
    · intro c w u g _
      exact AuthenticatedSetupSteps.handle_program (AuthenticatedForward.boundProtocol sid) adv k ∅ c w u g
  have hClassical : ClassicalLaw (W := W) (Ref := Ref) M repr (nativeStep sid H)
      (fun _ => True) := by
    intro j e u g ρ _
    exact closedClassical sid encS H k j e u.1 u.2 g ρ
  rw [QMachine.run_eq_closedCall, stockInit_replay, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext s
  exact (runFrom_native M repr setup _ hClassical (fun _ _ _ _ _ _ => trivial) Y
    ((PassiveRuntime.Memory.fresh s.1,{}),passiveBank (oldInitial sid H s)) ρ trivial).symm.trans
      (kernel_replay sid H k Y hY s ρ).symm

end AuthenticatedHonest
end QromOT.BatchOT.Global
