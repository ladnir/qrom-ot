import EchoOT.BatchOT.Global.ReceiverDummyIdealFusion
import EchoOT.BatchOT.Global.ReceiverDummyNaturality

/-! # The ideal global execution for an arbitrary real receiver adversary -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverDummyIdeal
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable GlobalLayout
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

set_option maxHeartbeats 2400000 in
/-- Absorb the real adversary into the ideal simulator. Every external
caller, including its coherent oracle access, obtains the original ideal
relay execution on the joint environment. The simulator depends only on A. -/
theorem execution_eq (sid : Sid) (encS : ProbComp P.EncCoins)
    (A : RealAdv (P := P) (Sid := Sid) (LA := LA) (AR := AR)) (Z : ReceiverDummy.Env P Sid AQ AR LA)
    (κ : ℕ) (z : List Bool) :
    SetupPorts.exec (canonicalSetup P Sid) (ReceiverWrite.endpoint (addressBits P Sid) (answerBits P) sid)
      (simulator sid encS A) {1} Z κ z =
      ReceiverRuntime.execution sid encS (ReceiverDummy.joint A Z) κ z := by
  let G := canonicalSetup P Sid κ
  let S := (ReceiverRuntime.simulator sid encS) κ {1}
  let B := (widen (LC := ControlLend P Sid) (CS := ControlSpec P Sid) S).gLiftAdversary
    (LP := LP P) (Out := OTOutput P.Output)
  let I := ((((ReceiverWrite.endpoint (P := P) (addressBits P Sid) (answerBits P) sid) κ {1}).routeCorrupt {1}).shareRight)
  let K := fullOuter A κ {1}
  let Zf := SetupPorts.liftEnvironment (ControlL := fun _ => ControlLend P Sid) (ControlSpec := ControlSpec P Sid) Z
  let Y := Zf κ z
  have eh := fusion (LP := LP P) (Out := OTOutput P.Output) (LC := ControlLend P Sid)
    (CS := ControlSpec P Sid) (clean (A κ {1})) S
  let F := (widen (LC := ControlLend P Sid) (CS := ControlSpec P Sid)
    ((clean (A κ {1})).comp S.passRight)).gLiftAdversary (LP := LP P) (Out := OTOutput P.Output)
  change ((F.comp I).comp G).run Y (Z.init κ z) = _
  have hF : F = K.comp B := eh
  rw [hF]
  change (((K.comp B).comp I).comp G).run Y (Z.init κ z) = _
  rw [QMachine.run_comp_assoc (K.comp B) I G,QMachine.run_comp_assoc K B (I.comp G),QMachine.run_comp]
  rw [← QMachine.run_comp_assoc B I G]
  erw [ReceiverDummy.full_link A Z κ z]
  rfl

end EchoOT.BatchOT.Global.ReceiverDummyIdeal
