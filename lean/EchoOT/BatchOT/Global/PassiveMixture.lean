import EchoOT.BatchOT.Global.PassiveStockFlat
import EchoOT.BatchOT.Global.PassiveWide
import EchoOT.BatchOT.Global.PassiveInit

/-! # Coupling the global passive execution to local FS initialization -/
noncomputable section
namespace EchoOT.BatchOT.Global.PassiveFlat
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOTq.Passive Compact FixedTables Programmable GlobalLayout
open Receiver.Rows
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

omit [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem flat_start (sid : Sid) (bank : Sid → Tables P) (H : Receiver.Rows.RowHiding P)
    (c : PassiveCoins H) (Z : ReceiverRuntimeHybrid.Env P Sid) (κ : ℕ) (z : List Bool) :
    (ProbOracleComp.runWith (PassiveRuntime.fixedCall sid H {tables := bank}) (Z κ z)
      ((.fresh c,{}),Z.init κ z)).map Prod.fst =
      (ProbOracleComp.runWith (wide sid bank) (Z κ z)
      ((canonical H (bank sid) c,{}),Z.init κ z)).map Prod.fst :=
  flat_run sid H bank (Z κ z) ((.fresh c,{}),Z.init κ z)

/-- After exposing the independent target bank, the joint law of the global
ideal execution is exactly the local conditioned-table law. The auxiliary
bank is independent of the coins in the target simulator. -/
theorem execution_mixed (sid : Sid) (encS : ProbComp P.EncCoins) (H : Receiver.Rows.RowHiding P)
    (ghost : FS.State P) (Z : ReceiverRuntimeHybrid.Env P Sid) (κ : ℕ) (z : List Bool) :
    SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
      (PassiveRuntime.simulator sid encS H) ∅ Z κ z =
      (independentTables P Sid).eval.bind fun base =>
      (ReceiverSessionLaw.single P).bind fun T => (passiveCoins encS H).eval.bind fun c =>
      (ProbOracleComp.runWith (act (PassiveView.conditioned H T c))
        (ReceiverPublicCaller.caller sid base (Z κ z))
        ((⟨PassiveView.view H c T c.ρ,.keys⟩,{}),ReceiverWide.prepare (Z.init κ z))).map Prod.fst := by
  rw [PassiveRuntime.execution_eq,ReceiverSessionLaw.resample sid]
  apply congrArg (PMF.bind _)
  funext base
  let k (T : Tables P) (v : Compact.PassiveView P) :=
    (ProbOracleComp.runWith (act T) (ReceiverPublicCaller.caller sid base (Z κ z))
      (((⟨v,.keys⟩ : PassiveRuntime.Active P),{}),ReceiverWide.prepare (Z.init κ z))).map Prod.fst
  refine Eq.trans ?_ (PassiveView.joint_law encS H k)
  apply congrArg (PMF.bind _)
  funext T
  apply congrArg (PMF.bind _)
  funext c
  rw [flat_start,Function.update_self]
  exact PassiveWide.fixed_run sid base T ghost (Z κ z) (canonical H T c,{}) (Z.init κ z)

end EchoOT.BatchOT.Global.PassiveFlat
