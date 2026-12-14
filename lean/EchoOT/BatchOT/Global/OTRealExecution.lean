import EchoOT.BatchOT.Global.OTRealCompile

/-! # Identifying the public-setup real experiment with the native four-port OT caller -/
noncomputable section
namespace EchoOT.BatchOT.Global.OTReal

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable ReceiverReal SessionRouting GlobalLayout
open ReceiverRuntime (Schedule)
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- This identification uses only the public input interface of the real setup. The environment's
superposition may mix the target and other SIDs before it starts the protocol. -/
theorem execution_eq_local (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (C : Finset (Fin 2)) (hc : C ≠ {1})
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output)
      (Schedule P) (Option (FS.Message P)) (SetupL P Sid) PublicSpec (PL P) (NL P))
    (κ : ℕ) (z : List Bool) :
    qgExec (publicSetup (P := P) (Sid := Sid)) (OTReal.protocol sid encS keyS)
      ReceiverReal.adversary C Z κ z =
      (independentTables P Sid).eval.bind fun base =>
        (localReal encS keyS κ C).run (ReceiverPublicCaller.caller sid base (Z κ z))
          (ReceiverWide.prepare (Z.init κ z)) := by
  rw [execution_eq_native sid encS keyS C hc, ReceiverSessionLaw.resample sid]
  apply congrArg (PMF.bind (independentTables P Sid).eval)
  funext base
  rw [QMachine.run_eq_closedCall]
  have init (k : FS.State P → PMF Bool) :
      (localReal encS keyS κ C).init.eval.bind k =
        (ReceiverSessionLaw.single P).bind fun t => (recvCoinsS P keyS).eval.bind fun r =>
        (sendCoinsS P encS).eval.bind fun c => k (ReceiverFSFaithful.initialState t r c) :=
    ReceiverInitializers.real_init encS keyS κ k
  erw [init]
  apply congrArg (PMF.bind _)
  funext t
  simp only [Function.update_self]
  apply congrArg (PMF.bind _)
  funext r
  apply congrArg (PMF.bind _)
  funext c
  exact fixed_compile sid base (ReceiverFSFaithful.initialState t r c) encS keyS κ C
    (Z κ z) (Z.init κ z)

end EchoOT.BatchOT.Global.OTReal
