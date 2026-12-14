import EchoOT.BatchOT.Global.ReceiverGlobalBound

/-! # Folding a public receiver adversary into its environment -/
noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverDummy

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable ReceiverReal
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid W AdvQ AdvR : Type} [Session Sid] {LAdv : ℕ → AdvQ → Type}

abbrev Adv (P : Params) (Sid AdvQ AdvR : Type) [Session Sid] (LAdv : ℕ → AdvQ → Type) :=
  QGlobalExecAdversary 2 (BatchInput P) (OTOutput P.Output)
    (Schedule P) (Option (FS.Message P)) AdvQ AdvR (SetupL P Sid) PublicSpec (PL P) (NL P) LAdv

abbrev Env (P : Params) (Sid AdvQ AdvR : Type) [Session Sid] (LAdv : ℕ → AdvQ → Type) :=
  QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR
    (SetupL P Sid) PublicSpec (PL P) LAdv

abbrev WireL (P : Params) (Sid : Type) [Session Sid] :=
  Sum.elim (Sum.elim (LP P) (Sum.elim (LP P) (fun _ : Schedule P => Empty))) (SetupL P Sid 0)

abbrev WideSpec (P : Params) :=
  protocolSpec 2 (BatchInput P) (OTOutput P.Output) (RoutedNetQ 2 (BatchInput P) (Schedule P))
    (RoutedNetR (OTOutput P.Output) (Option (FS.Message P))) ⊕ₒ PublicSpec

abbrev Expanded (P : Params) (Sid W : Type) [Session Sid] := QPorts W (WireL P Sid) (WideSpec P)

abbrev outer (A : Adv P Sid AdvQ AdvR LAdv) (κ : ℕ) :=
  (A κ {1}).gLiftAdversary (LP := LP P) (In := BatchInput P) (Out := OTOutput P.Output)

/-- Project the adversary's imports onto the receiver relay. The routed party
port is inert in this corruption case. Scheduling retains its routed reply tag. -/
def narrow : (q : QOp W ⊕ (Σ i, WireL P Sid i ↪ W)) →
    ProbOracleComp (ReceiverPublicCaller.Input P Sid W) (Expanded P Sid W q)
  | .inl op => ProbOracleComp.query (spec := ReceiverPublicCaller.Input P Sid W) (.inl op)
  | .inr ⟨.inl (.inl p),e⟩ =>
    ProbOracleComp.query (spec := ReceiverPublicCaller.Input P Sid W) (.inr ⟨.inl (.inl p),e⟩)
  | .inr ⟨.inl (.inr (.inl _)),_⟩ => pure (.inl none)
  | .inr ⟨.inl (.inr (.inr j)),e⟩ =>
    Sum.inr <$> ProbOracleComp.query (spec := ReceiverPublicCaller.Input P Sid W) (.inr ⟨.inl (.inr j),e⟩)
  | .inr ⟨.inr g,e⟩ => ProbOracleComp.query (spec := ReceiverPublicCaller.Input P Sid W) (.inr ⟨.inr g,e⟩)

/-- Host the original adversary alongside the caller, retaining its private
classical state, before projecting the resulting program onto the relay. -/
def jointProgram (A : Adv P Sid AdvQ AdvR LAdv) (Z : Env P Sid AdvQ AdvR LAdv) (κ : ℕ) (z : List Bool) :
    ProbOracleComp (ReceiverPublicCaller.Input P Sid (Z.Reg κ ⊕ A.Reg κ)) Bool :=
  ProbOracleComp.simulate narrow (((outer A κ).host (Z.Reg κ)).link (Z κ z))

def joint (A : Adv P Sid AdvQ AdvR LAdv) (Z : Env P Sid AdvQ AdvR LAdv) : ReceiverRuntimeHybrid.Env P Sid where
  Reg κ := Z.Reg κ ⊕ A.Reg κ
  wires _ := inferInstance
  prog := jointProgram A Z
  init κ z := zeroExtend (Z.init κ z) (Wires.card (A.Reg κ))

end EchoOT.BatchOT.Global.ReceiverDummy
