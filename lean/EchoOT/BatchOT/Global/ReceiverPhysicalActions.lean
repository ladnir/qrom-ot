import EchoOT.BatchOT.Global.ReceiverRuntimeStock

/-! # Actions of a physical receiver in a stock global activation -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverPhysicalTrigger

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable GlobalLayout SessionRouting
open ReceiverBasisRead

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
variable [Nonempty P.Table] [Nonempty P.Seed]

abbrev Size (P : Params) (Sid : Type) [Session Sid] := addressBits P Sid + answerBits P
abbrev StockReg (P : Params) (Sid : Type) [Session Sid] := (Fin (Size P Sid) ⊕ Empty) ⊕ Empty
abbrev StockState (P : Params) (Sid : Type) := (Unit × BatchState P) × State P Sid

abbrev Read (P : Params) := Σ h : HashPort, Word (h.inputBits P)
abbrev Action (P : Params) := Read P ⊕ ReceiverWrite.RequestWrite P
abbrev ActionSpec (P : Params) : Action P → Type :=
  (fun q : Read P => Word (q.1.outputBits P)) ⊕ₒ (fun _ => Bool)

/-- The local program specifies which cells to read, never their values. -/
def physical (sid : Sid) : (q : Action P) → ReceiverRuntime.Runtime P Sid (ActionSpec P q)
  | .inl ⟨h,x⟩ => ReceiverRuntime.readNative sid h x
  | .inr req => ReceiverRuntime.install req

def programReader {Tape K α : Type} (sid : Sid) (init : ProbComp Tape)
    (Y : Tape → K → ProbOracleComp (ActionSpec P) α) :
    QGlobalExecAdversary 2 (BatchInput P) (OTOutput P.Output)
      (ReceiverWrite.Back P) ReceiverWrite.Reply K α
      (fun _ => PublicLend (addressBits P Sid) (answerBits P)) PublicSpec (fun _ => LP P)
      (ReceiverWrite.ClassicalL (ReceiverWrite.Back P)) (ReceiverWrite.ClassicalL K) where
  Reg _ := Fin (Size P Sid)
  machine _ _ := {
    State := Tape
    init := init
    handle := fun k t => do
      let out ← ProbOracleComp.simulate (physical sid) (Y t k)
      pure (out,t) }

abbrev stockProgram {Tape K α : Type} (sid : Sid) (init : ProbComp Tape)
    (Y : Tape → K → ProbOracleComp (ActionSpec P) α) (κ : ℕ) :=
  qgExecMachine (canonicalSetup P Sid) (ReceiverWrite.endpoint (addressBits P Sid) (answerBits P) sid)
    (SetupPorts.liftAdversary (ControlL := fun _ => ControlLend P Sid) (ControlSpec := ControlSpec P Sid)
      (programReader sid init Y)) κ ({1} : Finset (Fin 2))

def algebraic (sid : Sid) (q : Action P) (g : State P Sid) : PMF (ActionSpec P q × State P Sid) :=
  match q with
  | .inl ⟨h,x⟩ => PMF.pure (portAnswer (g.tables sid) h x,g)
  | .inr req => PMF.pure (installFresh g sid (.receiver req.1 req.2))

end EchoOT.BatchOT.Global.ReceiverPhysicalTrigger
