module

public import QromOT.Grouped.Controller

/-! # One native authenticated simulator for every corruption set -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOTq QromOT.BatchOT.Global.AuthenticatedAbsorb
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 800000

variable {P : Params} {S : Shape P} {Sid AQ AR : Type} {LA : ℕ → AQ → Type}
  [LocalCodec S.codec] [Nonempty S.codec.Random] [Nonempty P.OutSeed] [Nonempty S.D]
  [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (E : S.Encoding Sid) (sid : Sid) (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)

def Sim.init (S : Shape P) [Nonempty S.D] [Nonempty S.codec.Random] :
    ProbComp (Sim.Memory S) := do
  let r ← S.receiverCoins key
  let s ← S.senderCoins enc
  let keys ← samplePi (ι := S.Index) key
  let k ← ProbComp.uniform S.First
  let z ← ProbComp.uniform S.Masks
  let h ← ProbComp.uniform (BitVec P.wb)
  let tags ← ProbComp.uniform (P.Check → ZMod 2)
  let pads ← ProbComp.uniform (Fin P.n → P.M)
  let correction ← ProbComp.uniform P.Choice
  return { tape := ⟨r,s,Function.curry keys,k,z,h,tags,pads,correction⟩ }

namespace Encoding

variable [∀ x, Nonempty (S.Value x)]

def serve (C : Finset (Fin 2)) {M : Type} (init : ProbComp M)
    (step : S.Schedule → M → Sim.Code S (Option S.Message × M)) :
    QMachine E.Scratch (Sum.elim (Sum.elim (LP P) (Sim.BackL S 0))
      (Inside (Cslib.Crypto.Protocols.UC.GlobalPort.access (held sid 2) Position.party C)
        (E.setupL 0)))
      (netSpec (Sim.Net S) (Sim.Answer P) ⊕ₒ
        Inside (Cslib.Crypto.Protocols.UC.GlobalPort.access (held sid 2) Position.party C) (setupR S))
      (Sim.Lend S 0) (netSpec (Sim.Control S) (Sim.Return S)) where
  State := M
  init := init
  handle
    | .inl _ => fun m => pure (.inl none,m)
    | .inr q => fun m => (fun (msg,m') => (Sum.inr msg,m')) <$>
        ProbOracleComp.simulate (E.physical sid C) (step q m)

abbrev Mail (S : Shape P) := Option S.Message × Option S.Message

def route (q : S.Schedule) (s : Mail S) : Option S.Message × Mail S :=
  match q with
  | .deliver _ => (none,s)
  | .read i => (if i = 0 then s.1 else s.2,s)
  | .inject i m => (none,if i = 0 then (some m,s.2) else (s.1,some m))

def controller : E.Controller sid where
  Reg _ := E.Scratch
  machine _ C :=
    if C = Finset.univ then {
      State := Mail S
      init := pure (none,none)
      handle
        | .inl _ => fun m => pure (.inl none,m)
        | .inr q => fun m => pure (Prod.map Sum.inr id (route q m)) }
    else if C = ∅ then
      E.serve sid C (M := S.Memory) (do
        let r ← S.receiverCoins key
        let s ← S.senderCoins enc
        return { r,s }) Sim.honest
    else E.serve sid C (Sim.init enc key S) (Sim.single C)

/-- The simulator is fixed before learning anything about the environment,
its auxiliary input or its quantum advice. -/
def simulator (A : E.RealAdv sid AQ AR LA) : E.IdealAdv sid AQ AR LA :=
  compSim A (E.controller sid enc key)

abbrev Caller (C : Finset (Fin 2)) (AQ AR : Type) (LA : ℕ → AQ → Type) :=
  QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) AQ AR
    (fun k => Inside (outside (held sid 2) Position.party C) (E.setupL k))
    (Inside (outside (held sid 2) Position.party C) (setupR S)) (fun _ => LP P) LA

abbrev relay := dummy (held sid 2) Position.party E.setupL (setupR S) (fun _ => LP P)
  (fun _ (_ : S.Schedule) => Empty) (Out := OTOutput P.Output) (NR := Option S.Message)

variable [Fintype Sid] [DecidableEq Sid]

/-- Exact reduction on the same authenticated global resource. The arbitrary
adversary is absorbed once, on both sides, preserving all direct setup calls. -/
theorem paired (A : E.RealAdv sid AQ AR LA) (C : Finset (Fin 2))
    (Z : E.Caller sid C AQ AR LA) (κ : ℕ) (z : List Bool) :
    (Quantum.GlobalPort.exec E.setup (E.real sid enc key) A C Z κ z,
      Quantum.GlobalPort.exec E.setup (E.ideal sid) (E.simulator sid enc key A) C Z κ z) =
    (Quantum.GlobalPort.exec E.setup (E.real sid enc key) (E.relay sid) C (scopedJoint A C Z) κ z,
      Quantum.GlobalPort.exec E.setup (E.ideal sid) (E.controller sid enc key) C
        (scopedJoint A C Z) κ z) :=
  exec_pair_eq_dummy E.setup (E.real sid enc key) (E.ideal sid) A (E.controller sid enc key) C Z κ z

end Encoding
end QromOT.BatchOT.Grouped.Shape
