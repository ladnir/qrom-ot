import EchoOT.BatchOT.Global.M6SimLowerExec
import EchoOT.BatchOT.Global.M6SimLowerSender

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimLowerAll

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort
open EchoOT.BatchOTq AuthenticatedReceiver AuthenticatedLayout
open M6SimLower (IsLowerable)
open OracleComp (QueriesSatisfy)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.OutSeed]
  [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}]

variable (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : EchoOT.BatchOT.CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)

theorem lowerable (k : ℕ) (C : Finset (Fin 2)) (q : Control P)
    (s : ((M6SimBudget.controller sid encS keyS cfg H).machine k C).State) :
    QueriesSatisfy IsLowerable
      ((((M6SimBudget.controller sid encS keyS cfg H).machine k C).handle q).run s) := by
  revert s
  by_cases h₀ : C = ∅
  · rw [show (M6SimBudget.controller sid encS keyS cfg H).machine k C =
        (AuthenticatedHonest.simulator sid encS H).machine k C by simp [M6SimBudget.controller,h₀]]
    exact M6SimLowerController.honest sid encS H k C q
  by_cases hs : C = {0}
  · rw [show (M6SimBudget.controller sid encS keyS cfg H).machine k C =
        (AuthSender.core sid keyS cfg).machine k C by simp [M6SimBudget.controller,hs]]
    exact M6SimLowerSender.lowerable sid keyS cfg k C q
  by_cases hr : C = {1}
  · rw [show (M6SimBudget.controller sid encS keyS cfg H).machine k C =
        (AuthenticatedReceiver.core sid encS).machine k C by simp [M6SimBudget.controller,hr]]
    exact M6SimLowerReceiver.lowerable sid encS k C q
  · rw [show (M6SimBudget.controller sid encS keyS cfg H).machine k C =
        (AuthenticatedBoth.relay sid).machine k C by simp [M6SimBudget.controller,h₀,hs,hr]]
    intro s
    cases q <;> exact .pure _

theorem controller_elementary (k : ℕ) (C : Finset (Fin 2)) (q : Control P)
    (s : ((M6SimLowerController.controller sid encS keyS cfg H).machine k C).State) :
    QueriesSatisfy IsElementaryReq
      ((((M6SimLowerController.controller sid encS keyS cfg H).machine k C).handle q).run s) :=
  M6SimLowerController.machine_elementary _ (fun q s => lowerable sid encS keyS cfg H k C q s) q s

open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)

theorem exec_eq {AQ AR : Type} {LA : ℕ → AQ → Type}
    (A : RealAdv P sid AQ AR LA) (C : Finset (Fin 2))
    (Z : AuthenticatedAbsorb.Env (D := held sid 2) (owner := Position.party)
      (In := BatchInput P) (Out := OTOutput P.Output) (AQ := AQ) (AR := AR)
      (LG := SetupL P Sid) (B := SetupR P) (LP := ReceiverReal.PL P) (LA := LA) C)
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
      (M6SimLowerController.simulator sid encS keyS cfg H A) C Z k z =
    Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
      (AuthenticatedOT.simulator sid encS keyS cfg H A) C Z k z := by
  rw [M6SimBudget.simulator_eq]
  exact M6SimLowerExec.exec_eq (M6SimBudget.controller sid encS keyS cfg H) A _ _ C Z k z

end EchoOT.BatchOT.Global.M6SimLowerAll
