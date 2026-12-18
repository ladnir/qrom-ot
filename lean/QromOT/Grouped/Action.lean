module

public import QromOT.Grouped.Native
public import QromOT.Global.Authenticated.AbsorbDummy
public import QromOT.Global.Authenticated.AbsorbSimulator

/-! # Native controller ports. The caller cannot supply its own origin. -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOTq

namespace Sim
variable {P : Params} (S : Shape P)

abbrev Back := OTBackdoor ⊕ Writes S.Value
abbrev Reply := OTBackdoorReply ⊕ Bool
abbrev BackL := Quantum.ProgrammableRO.controlLend S.Value (fun _ (_ : OTBackdoor) => Empty)
abbrev Net := RoutedNetQ 2 (BatchInput P) (Back S)
abbrev Answer (P : Params) := RoutedNetR (OTOutput P.Output) Reply
abbrev Code := ProbOracleComp (S.Value ⊕ₒ netSpec (Net S) (Answer P))
abbrev Control := RoutedNetQ 2 (BatchInput P) S.Schedule
abbrev Return := RoutedNetR (OTOutput P.Output) (Option S.Message)
abbrev Lend (_ : ℕ) := Sum.elim (LP P) (fun _ : S.Schedule => Empty)

variable {S}

def read {α : Type} (p : S.Code α) : Code S α :=
  ProbOracleComp.simulate (fun x => ProbOracleComp.query (.inl x)) p

def ask (q : Net S) : Code S (Answer P) :=
  ProbOracleComp.query (spec := S.Value ⊕ₒ netSpec (Net S) (Answer P)) (.inr q)

def status : Code S (Bool × Bool) := do
  match ← ask (S := S) (.inr (.inl .query)) with
  | .inr (.inl (.status st)) => return (st.senderReady,st.receiverReady)
  | _ => return (false,false)

def signal (q : OTBackdoor) : Code S Unit := do
  let _ ← ask (S := S) (.inr (.inl q))
  return ()

def submit (w : Writes S.Value) : Code S Unit := do
  let _ ← ask (S := S) (.inr (.inr w))
  return ()

def selected (σ : P.Choice) : Code S P.Output := do
  let _ ← ask (S := S) (.inl (1,.choose σ))
  let _ ← signal (S := S) .deliver
  match ← ask (S := S) (.inl (1,.query)) with
  | .inl (some (.delivered x)) => return x
  | _ => return 0

def send (m : P.Pairs) : Code S Unit := do
  let _ ← ask (S := S) (.inl (0,.send m))
  signal .deliver

end Sim

namespace Encoding
open Sim
variable {P : Params} {S : Shape P} {Sid : Type}
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2))

abbrev RealAdv (AQ AR : Type) (LA : ℕ → AQ → Type) :=
  Quantum.GlobalPort.ScopedAdv 2 (held sid 2) Position.party (BatchInput P) (OTOutput P.Output)
    S.Schedule (Option S.Message) AQ AR E.setupL (setupR S)
    (fun _ => LP P) (fun _ _ => Empty) LA

abbrev IdealAdv (AQ AR : Type) (LA : ℕ → AQ → Type) :=
  Quantum.GlobalPort.ScopedAdv 2 (held sid 2) Position.party (BatchInput P) (OTOutput P.Output)
    (Back S) Sim.Reply AQ AR E.setupL (setupR S)
    (fun _ => LP P) (BackL S) LA

abbrev Controller := E.IdealAdv sid (Control S) (Return S) (Sim.Lend S)
abbrev SimWire := E.Scratch ⊕ Empty
abbrev SimPorts := QPorts E.SimWire
  (Sum.elim (Sum.elim (LP P) (BackL S 0))
    (Inside (access (held sid 2) Position.party C) (E.setupL 0)))
  (netSpec (Net S) (Sim.Answer P) ⊕ₒ
    Inside (access (held sid 2) Position.party C) (setupR S))

variable [∀ x, Nonempty (S.Value x)]

def publicRead (x : S.Address) : ProbOracleComp (E.SimPorts sid C) (S.Value x) := do
  let w := E.address.width + E.width
  let a := Fin.append (E.address.enc (sid,x)) (0 : Fin E.width → Bool)
  let _ ← ProbOracleComp.query (spec := E.SimPorts sid C)
    (.inl ⟨w,Function.Embedding.inl,.unitary (OracleLayout.xorConstGate a)⟩)
  let _ ← ProbOracleComp.query (spec := E.SimPorts sid C)
    (.inr ⟨.inr (⟨.adversary,trivial⟩,.eval), Function.Embedding.inl⟩)
  let y ← ProbOracleComp.query (spec := E.SimPorts sid C)
    (.inl ⟨w,Function.Embedding.inl,.measure⟩)
  let _ ← ProbOracleComp.query (spec := E.SimPorts sid C)
    (.inl ⟨w,Function.Embedding.inl,.unitary (OracleLayout.xorConstGate y)⟩)
  return Function.invFun (E.answer x) (fun j => y (Fin.natAdd E.address.width j))

def physical : (q : S.Address ⊕ Net S) → ProbOracleComp (E.SimPorts sid C)
    ((S.Value ⊕ₒ netSpec (Net S) (Sim.Answer P)) q)
  | .inl x => E.publicRead sid C x
  | .inr (.inl p) => ProbOracleComp.query (spec := E.SimPorts sid C) (.inr ⟨.inl (.inl p),(Function.Embedding.ofIsEmpty : Empty ↪ E.SimWire)⟩)
  | .inr (.inr (.inl q)) => ProbOracleComp.query (spec := E.SimPorts sid C)
      (.inr ⟨.inl (.inr (.inl q)),(Function.Embedding.ofIsEmpty : Empty ↪ E.SimWire)⟩)
  | .inr (.inr (.inr w)) => ProbOracleComp.query (spec := E.SimPorts sid C)
      (.inr ⟨.inl (.inr (.inr w)),(Function.Embedding.ofIsEmpty : Empty ↪ E.SimWire)⟩)

end Encoding
end QromOT.BatchOT.Grouped.Shape
