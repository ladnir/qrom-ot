import EchoOT.BatchOT.Global.M6HonestQPTSeedBridgeRun

/-! The explicit decoding defaults preserve complete initialized native executions. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6HonestQPTSeedBridge

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq AuthenticatedLayout Programmable ReceiverReal
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Full authenticated execution is unchanged by the explicit default, for
arbitrary scoped adversary and environment and every static corruption. -/
theorem exec_eq {AQ AR : Type} {LA : ℕ → AQ → Type}
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (seed : P.Seed) (d : P.Table)
    (r : RecvCoins P)
    (A : Quantum.GlobalPort.ScopedAdv 2 (held sid 2) Position.party
      (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P)) AQ AR
      (AuthenticatedLayout.SetupL P Sid) (SetupR P) (ReceiverReal.PL P) (ReceiverReal.NL P) LA)
    (C : Finset (Fin 2))
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) AQ AR
      (fun k => Inside (outside (held sid 2) Position.party C) (AuthenticatedLayout.SetupL P Sid k))
      (Inside (outside (held sid 2) Position.party C) (SetupR P)) (ReceiverReal.PL P) LA)
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (nativeSetup P Sid) (M6HonestQPTSeed.protocol sid encS keyS seed d) A C Z k z =
      Quantum.GlobalPort.exec (nativeSetup P Sid) (M6Real.protocol sid encS keyS) A C Z k z := by

  have hf := M6HonestQPTFallbackRun.exec_eq sid encS keyS d r A C Z k z
  refine Eq.trans ?_ hf
  rw [M6RealExec.exec_eq (M6HonestQPTSeed.rawProtocol sid encS keyS seed d) (nativeSetup P Sid) A C Z k z,
    M6RealExec.exec_eq (M6HonestQPTFallback.rawProtocol sid encS keyS d) (nativeSetup P Sid) A C Z k z]
  rw [AuthenticatedAbsorb.exec_eq_dummy (nativeSetup P Sid) (M6HonestQPTSeed.rawProtocol sid encS keyS seed d) A C Z k z,
    AuthenticatedAbsorb.exec_eq_dummy (nativeSetup P Sid) (M6HonestQPTFallback.rawProtocol sid encS keyS d) A C Z k z]
  let Z' := AuthenticatedAbsorb.scopedJoint A C Z
  let Y := Quantum.GlobalPort.bindEnv (LG := AuthenticatedLayout.SetupL P Sid) (B := SetupR P)
    (outside (held sid 2) Position.party C) Z'
  exact stock_run sid encS keyS seed d k C (Y k z) (Y.init k z)

end EchoOT.BatchOT.Global.M6HonestQPTSeedBridge
