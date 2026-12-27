module

public import QromOT.Grouped.EightNative
public import QromOT.Global.Authenticated.AbsorbScope

/-! # Native controller ports. The caller cannot supply its own origin. -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOT.Grouped.Eight.Ring

namespace Sim
variable (S : Suite)

abbrev Back := OTBackdoor ⊕ Writes S.Value
abbrev Reply := OTBackdoorReply ⊕ Bool
abbrev BackL := Quantum.ProgrammableRO.controlLend S.Value (fun _ (_ : OTBackdoor) => Empty)
abbrev Control := RoutedNetQ 2 S.Request S.Schedule
abbrev Return := RoutedNetR S.Result (Option S.Message)
abbrev Lend (_ : ℕ) := Sum.elim (Encoding.LP S) (fun _ : S.Schedule => Empty)

end Sim

namespace Encoding
open Sim
variable {S : Suite} {Sid : Type}
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2))

abbrev RealAdv (AQ AR : Type) (LA : ℕ → AQ → Type) :=
  Quantum.GlobalPort.ScopedAdv 2 (held sid 2) Position.party S.Request S.Result
    S.Schedule (Option S.Message) AQ AR E.setupL (setupR S)
    (fun _ => LP S) (fun _ _ => Empty) LA

abbrev IdealAdv (AQ AR : Type) (LA : ℕ → AQ → Type) :=
  Quantum.GlobalPort.ScopedAdv 2 (held sid 2) Position.party S.Request S.Result
    (Back S) Sim.Reply AQ AR E.setupL (setupR S)
    (fun _ => LP S) (BackL S) LA

abbrev Controller := E.IdealAdv sid (Control S) (Return S) (Sim.Lend S)

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

abbrev Caller (C : Finset (Fin 2)) (AQ AR : Type) (LA : ℕ → AQ → Type) :=
  QGlobalEnvironment 2 S.Request S.Result AQ AR
    (fun k => Inside (outside (held sid 2) Position.party C) (E.setupL k))
    (Inside (outside (held sid 2) Position.party C) (setupR S)) (fun _ => LP S) LA

open QromOT.BatchOT.Global.AuthenticatedAbsorb

abbrev relay := dummy (held sid 2) Position.party E.setupL (setupR S) (fun _ => LP S)
  (fun _ (_ : S.Schedule) => Empty) (Out := S.Result) (NR := Option S.Message)


variable [Fintype Sid] [DecidableEq Sid]

/-- The same linked environment tests both endpoints, for any subsequently
constructed controller. Its original quantum advice is retained. -/
theorem paired (enc : ProbComp Coins) (key : ProbComp S.SK)
    (D : E.Controller sid) (A : E.RealAdv sid AQ AR LA)
    (Z : E.Caller sid C AQ AR LA) (κ : ℕ) (z : List Bool) :
    (Quantum.GlobalPort.exec E.setup (E.real sid enc key) A C Z κ z,
      Quantum.GlobalPort.exec E.setup (E.ideal sid) (compSim A D) C Z κ z) =
    (Quantum.GlobalPort.exec E.setup (E.real sid enc key) (E.relay sid) C (scopedJoint A C Z) κ z,
      Quantum.GlobalPort.exec E.setup (E.ideal sid) D C (scopedJoint A C Z) κ z) :=
  exec_pair_eq_dummy E.setup (E.real sid enc key) (E.ideal sid) A D C Z κ z

end Encoding
end QromOT.BatchOT.Grouped.Eight.Suite
