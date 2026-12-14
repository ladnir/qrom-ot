import EchoOT.BatchOT.Global.SenderWideCompile
import EchoOT.BatchOT.Global.SenderShadowExecution
import EchoOT.BatchOT.Global.OTSampleCaller

/-! # Averaging the corrupt-sender oracle bank inside the local ideal caller -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.SenderWideExecution
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable CorruptSender
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

theorem shadow_eq_mixture (sid : Sid) (ghost : FS.State P)
    (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (Z : SenderRuntimeHybrid.Env P Sid) (κ : ℕ) (z : List Bool) :
    SenderRuntimeHybrid.shadowGame sid keyS cfg Z κ z =
      (independentTables P Sid).eval.bind fun base =>
        ((FS.SenderSim.flat keyS cfg).routeCorrupt {0}).run (ReceiverPublicCaller.caller sid base (Z κ z))
          (ReceiverWide.prepare (Z.init κ z)) := by
  rw [SenderShadowExecution.shadow_eq]
  apply congrArg (PMF.bind _)
  funext base
  rw [QMachine.run_eq_closedCall]
  have hinit : ((FS.SenderSim.flat keyS cfg).routeCorrupt {0}).init =
      (fun s => (s,({} : BatchState P))) <$> FS.SenderSim.init keyS := rfl
  rw [hinit,ProbComp.eval_map,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext s
  have hz : zeroExtend (ReceiverWide.prepare (P := P) (Z.init κ z)) (Wires.card Empty) =
      ReceiverWide.prepare (P := P) (Z.init κ z) := ReceiverIndependentProgramming.zeroExtend_none _
  erw [hz]
  exact SenderWideCompile.fixed_run sid base ghost keyS cfg (s,{}) (Z κ z) (Z.init κ z)

/-- Both the sampled caller and the ideal simulator execute once. The arbitrary tape used to
describe the four hash gates disappears under the target-table projection. -/
theorem shadow_eq_local [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (Z : SenderRuntimeHybrid.Env P Sid) (κ : ℕ) (z : List Bool) :
    SenderRuntimeHybrid.shadowGame sid keyS cfg Z κ z =
      ((FS.SenderSim.flat keyS cfg).routeCorrupt {0}).run (OTSampleCaller.caller sid (Z κ z))
        (ReceiverWide.prepare (Z.init κ z)) := by
  rw [OTSampleCaller.run]
  let ghost : FS.State P := (FS.protocol P encS keyS κ ∅).init.eval.support_nonempty.choose
  exact shadow_eq_mixture sid ghost keyS cfg Z κ z

end EchoOT.BatchOT.Global.SenderWideExecution
