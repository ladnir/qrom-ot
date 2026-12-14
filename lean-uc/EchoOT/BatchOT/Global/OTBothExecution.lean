import EchoOT.BatchOT.Global.OTBothTrace

/-! # Exact real/ideal global execution for the all-corrupt set -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.OTBoth
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq GlobalLayout Programmable ReceiverDummy
open ReceiverRuntime (Schedule)
variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

abbrev Observer (P : Params) (Sid : Type) [Session Sid] := QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output)
      (Schedule P) (Option (FS.Message P)) (ReceiverReal.SetupL P Sid) PublicSpec (ReceiverReal.PL P) (ReceiverReal.NL P)

def experiment (Z : Observer P Sid) (κ : ℕ) (z : List Bool) :=
  (independentTables P Sid).eval.bind fun bank =>
    (ProbOracleComp.runWith (mailbox bank) (Z κ z) ((none,none),Z.init κ z)).map Prod.fst

omit [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem ideal_eq (sid : Sid) (Z : Observer P Sid) (κ : ℕ) (z : List Bool) :
    SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
        (relay P Sid) Finset.univ Z κ z = experiment Z κ z := by
  have he : (ideal sid κ).run (Z κ z) (Z.init κ z) =
      SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
        (relay P Sid) Finset.univ Z κ z := (ReceiverActivation.publicView_run _ (Z κ z) (Z.init κ z)).symm
  have hi : (ideal sid κ).init.eval = (independentTables P Sid).eval.map (fun bank => mapIdeal bank (none,none)) := by
    change (qgExecMachine ..).init.eval = _
    erw [qgExecMachine_init]
    change ((do
      let g ← (fun t => ({tables := t} : State P Sid)) <$> independentTables P Sid
      let ot ← pure ({} : BatchState P)
      let mem ← pure ((none,none) : Mail P)
      return ((mem,ot),g)) : ProbComp _).eval = _
    simp [ProbComp.eval_map,PMF.map,Function.comp_def,mapIdeal]
  rw [← he,QMachine.run_eq_closedCall,hi,PMF.bind_map]
  unfold experiment
  apply congrArg (PMF.bind _)
  funext bank
  exact (fixed (ideal sid κ) bank (mapIdeal bank) (ideal_party sid κ bank) (ideal_net sid κ bank)
    (fun _ => rfl) (Z κ z) (none,none) (Z.init κ z)).symm

theorem real_eq (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (Z : Observer P Sid) (κ : ℕ) (z : List Bool) :
    qgExec (ReceiverReal.publicSetup (P := P) (Sid := Sid)) (OTReal.protocol sid encS keyS)
      ReceiverReal.adversary Finset.univ Z κ z = experiment Z κ z := by
  have hr : qgExec (ReceiverReal.publicSetup (P := P) (Sid := Sid)) (OTReal.protocol sid encS keyS)
      ReceiverReal.adversary Finset.univ Z κ z = qgExec (ReceiverReal.setup (P := P) (Sid := Sid))
      (OTReal.fullProtocol sid encS keyS) ReceiverReal.adversary Finset.univ Z κ z := by
    unfold qgExec qgExecMachine
    rw [OTReal.protocol_other sid encS keyS κ Finset.univ (by decide)]
    apply QMachine.run_comp_congr
    intro Y ρ
    exact ReceiverReal.publicSetup_run_eq κ Y ρ
  rw [hr]
  unfold qgExec
  change (real sid encS keyS κ).run (Z κ z) (Z.init κ z) = _
  rw [QMachine.run_eq_closedCall,OTReal.full_init_eval,PMF.bind_bind]
  unfold experiment
  apply congrArg (PMF.bind _)
  funext bank
  rw [PMF.bind_bind]
  let target := (ProbOracleComp.runWith (mailbox bank) (Z κ z) ((none,none),Z.init κ z)).map Prod.fst
  change _ = target
  trans (recvCoinsS P keyS).eval.bind (fun _ => target)
  rotate_left
  · exact PMF.bind_const _ _
  apply congrArg (PMF.bind _)
  funext r
  rw [PMF.bind_bind]
  trans (sendCoinsS P encS).eval.bind (fun _ => target)
  rotate_left
  · exact PMF.bind_const _ _
  apply congrArg (PMF.bind _)
  funext c
  rw [PMF.pure_bind]
  let st : OTReal.Local P := {sender := ⟨c,none,none,false,none,none⟩,r}
  exact (fixed (real sid encS keyS κ) bank (mapReal bank st)
    (fun i x s => real_party sid encS keyS κ bank st s i x)
    (fun q s => real_net sid encS keyS κ bank st s q)
    (fun _ => rfl) (Z κ z) (none,none) (Z.init κ z)).symm

/-- Both-corrupt parties expose only their two routed mailboxes; all adaptive
public quantum observations have exactly the same distribution in both worlds. -/
theorem exactExecution (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : Adv P Sid AQ AR LA) (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) :
    qgExec (ReceiverReal.publicSetup (P := P) (Sid := Sid)) (OTReal.protocol sid encS keyS) A
      Finset.univ Z κ z =
      SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
        (OTSimulator.fold A (relay P Sid)) Finset.univ Z κ z := by
  rw [OTFold.real_execution sid encS keyS Finset.univ (by decide),
    OTFold.ideal_execution,real_eq,ideal_eq]
end EchoOT.BatchOT.Global.OTBoth
