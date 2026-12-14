import EchoOT.BatchOT.Global.OTSimulator

/-! # Absorbing a global OT adversary at a static corruption set -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.OTFold
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq GlobalLayout Programmable ReceiverDummy ReceiverDummyIdeal

variable {P : Params} {Sid AQ AR : Type} [Session Sid] {LA : ℕ → AQ → Type}

/-- Fix the actual adversary at its public static corruption set. -/
def pin (A : Adv P Sid AQ AR LA) (C : Finset (Fin 2)) : Adv P Sid AQ AR LA where
  Reg := A.Reg
  machine κ _ := A κ C

abbrev caller (A : Adv P Sid AQ AR LA) (C : Finset (Fin 2)) (Z : Env P Sid AQ AR LA) :=
  joint (pin A C) Z

variable [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed]

/-- Folding preserves the full ideal execution, including the environment's
access to the public projection of the shared oracle before the first message. -/
theorem ideal_execution (sid : Sid) (B : OTSimulator.Relay (P := P) (Sid := Sid))
    (A : Adv P Sid AQ AR LA) (C : Finset (Fin 2)) (Z : Env P Sid AQ AR LA) (κ : ℕ) (z : List Bool) :
    SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
        (OTSimulator.fold A B) C Z κ z =
      SetupPorts.exec (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
        B C (caller A C Z) κ z := by
  let G := canonicalSetup P Sid κ
  let R := B κ C
  let N := (widen (LC := ControlLend P Sid) (CS := ControlSpec P Sid) R).gLiftAdversary
    (LP := LP P) (Out := OTOutput P.Output)
  let I := ((((OTEndpoint.endpoint (P := P) (addressBits P Sid) (answerBits P) sid) κ C).routeCorrupt C).shareRight)
  let K := fullOuter A κ C
  let Zf := SetupPorts.liftEnvironment (ControlL := fun _ => ControlLend P Sid) (ControlSpec := ControlSpec P Sid) Z
  let Y := Zf κ z
  have eh := fusion (LP := LP P) (Out := OTOutput P.Output) (LC := ControlLend P Sid)
    (CS := ControlSpec P Sid) (clean (A κ C)) R
  let F := (widen (LC := ControlLend P Sid) (CS := ControlSpec P Sid)
    ((clean (A κ C)).comp R.passRight)).gLiftAdversary (LP := LP P) (Out := OTOutput P.Output)
  change ((F.comp I).comp G).run Y (Z.init κ z) = _
  have hF : F = K.comp N := eh
  rw [hF]
  change (((K.comp N).comp I).comp G).run Y (Z.init κ z) = _
  rw [QMachine.run_comp_assoc (K.comp N) I G,QMachine.run_comp_assoc K N (I.comp G),QMachine.run_comp]
  rw [← QMachine.run_comp_assoc N I G]
  have hl := ReceiverDummy.full_link (pin A C) Z κ z
  change ((K.host (Z.Reg κ)).link Y) = _ at hl
  erw [hl]
  rfl

end EchoOT.BatchOT.Global.OTFold
