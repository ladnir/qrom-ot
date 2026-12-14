import EchoOT.BatchOT.Global.OTRealTrace
import EchoOT.BatchOT.Global.ReceiverInitializers

noncomputable section
namespace EchoOT.BatchOT.Global.OTReal
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable ReceiverReal SessionRouting GlobalLayout ReceiverIndependentProgramming
open ReceiverRuntime (Schedule)
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

omit [DecidableEq Sid] in
theorem full_init_eval (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (κ : ℕ) (C : Finset (Fin 2)) :
    (fullStock sid encS keyS κ C).init.eval =
      (independentTables P Sid).eval.bind fun bank =>
        (recvCoinsS P keyS).eval.bind fun r => (sendCoinsS P encS).eval.bind fun c =>
          PMF.pure (((),({sender := ⟨c,none,none,false,none,none⟩,r} : Local P)),bank) := by
  rw [qgExecMachine_init]
  simp [ReceiverReal.setup,fullProtocol,ReceiverReal.adversary]
  erw [ProbComp.eval_bind]
  apply congrArg (PMF.bind _)
  funext g
  erw [ProbComp.eval_bind]
  apply congrArg (PMF.bind _)
  funext r
  erw [ProbComp.eval_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
theorem execution_eq_native (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (C : Finset (Fin 2)) (hc : C ≠ {1})
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output)
      (Schedule P) (Option (FS.Message P)) (SetupL P Sid) PublicSpec (PL P) (NL P))
    (κ : ℕ) (z : List Bool) :
    qgExec (ReceiverReal.publicSetup (P := P) (Sid := Sid)) (OTReal.protocol sid encS keyS)
      ReceiverReal.adversary C Z κ z =
      (independentTables P Sid).eval.bind fun bank =>
        (recvCoinsS P keyS).eval.bind fun r => (sendCoinsS P encS).eval.bind fun c =>
          (native C sid bank
            (ReceiverFSFaithful.initialState (bank sid) r c)).run
            (ReceiverPublicCaller.relabel (Z κ z)) (Z.init κ z) := by
  have hreal : qgExec (publicSetup (P := P) (Sid := Sid)) (OTReal.protocol sid encS keyS) ReceiverReal.adversary C Z κ z =
      qgExec (ReceiverReal.setup (P := P) (Sid := Sid)) (fullProtocol sid encS keyS) ReceiverReal.adversary C Z κ z := by
    unfold qgExec qgExecMachine
    rw [protocol_other sid encS keyS κ C hc]
    apply QMachine.run_comp_congr
    intro Y ρ
    exact publicSetup_run_eq κ Y ρ
  rw [hreal]
  unfold qgExec
  change (fullStock sid encS keyS κ C).run (Z κ z) (Z.init κ z) = _
  rw [QMachine.run_eq_closedCall, full_init_eval, PMF.bind_bind]
  apply congrArg (PMF.bind (independentTables P Sid).eval)
  funext bank
  rw [PMF.bind_bind]
  apply congrArg (PMF.bind (recvCoinsS P keyS).eval)
  funext r
  rw [PMF.bind_bind]
  apply congrArg (PMF.bind (sendCoinsS P encS).eval)
  funext c
  rw [PMF.pure_bind]
  let s := ReceiverFSFaithful.initialState (bank sid) r c
  let N := native C sid bank s
  change _ = N.run (ReceiverPublicCaller.relabel (Z κ z)) (Z.init κ z)
  rw [QMachine.run_eq_closedCall]
  have hi : N.init = pure s := rfl
  rw [hi, ProbComp.eval_pure, PMF.pure_bind]
  have h := fixed_run sid encS keyS κ C bank s s (by rfl) (Z κ z)
    (zeroExtend (Z.init κ z) (Wires.card ReferenceReg))
  have h0 : zeroExtend (Z.init κ z) (Wires.card ReferenceReg) = Z.init κ z := zeroExtend_none _
  rw [h0] at h ⊢
  exact h


end EchoOT.BatchOT.Global.OTReal
