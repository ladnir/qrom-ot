import EchoOT.BatchOT.Global.AuthenticatedReceiver
import EchoOT.BatchOT.Global.ReceiverShadow

/-! # Hiding a salt slice until the activation that first uses the salt

An authenticated write changes the underlying bank in both executions. Before
the trigger the shadow is computed from that current bank at every evaluation.
The triggering activation uses the actual handler and discards the shadow.
-/

noncomputable section
namespace EchoOT.BatchOT.Global.AuthenticatedShadow

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Caller)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open EchoOT.BatchOTq AuthenticatedLayout

variable {P : Params} {Sid O I : Type} {LI Rep : I → Type} [Session Sid]

abbrev Setup (P : Params) (Sid : Type) := Quantum.ProgrammableRO.State Sid (Value (P := P))
abbrev Origin (Sid : Type) := Caller (Position Sid 2)
abbrev Core (P : Params) (Sid O I : Type) [Session Sid] (LI Rep : I → Type) :=
  QMachine O (fun _ : Empty => Empty) OracleSpec.empty
    (Sum.elim LI (Stamped (Position Sid 2) (SetupL P Sid 0)))
    (Rep ⊕ₒ Stamped (Position Sid 2) (SetupR P))

variable (M : Core P Sid O I LI Rep)

/-- A prefix either reaches the secret-dependent activation or advances the
classical state with a common reply that reveals no information on the salt. -/
def PrefixSteps (allowed : (P.Salt → M.State) → Setup P Sid → Prop)
    (stop : I → M.State → Bool) : Prop :=
  ∀ f g, allowed f g → ∀ i,
    (∀ n, stop i (f n) = true) ∨
      ∃ (r : Rep i) (f' : P.Salt → M.State), allowed f' g ∧
        ∀ n, stop i (f n) = false ∧ ((M.handle (.inl i)).run (f n)) = pure (r,f' n)

variable [DecidableEq Sid]

/-- The same stamped write advances every member of the prefix family. -/
def WriteSteps (allowed : (P.Salt → M.State) → Setup P Sid → Prop) : Prop :=
  ∀ f g, allowed f g → ∀ (c : Origin Sid) (w : Writes (Value (P := P))),
    ∃ (f' : P.Salt → M.State), allowed f' (g.program c w).2 ∧
      ∀ n, ((M.handle (.inr (c, .program w))).run (f n)) = pure ((g.program c w).1, f' n)

/-- Direct evaluations implement the current effective XOR gate. -/
def Gate (bank : M.State → Setup P Sid) : Prop :=
  ∀ (c : Origin Sid) s, ((M.handle (.inr (c,.eval))).run s) = (do
    WriteExecution.evalOn Function.Embedding.inr (xorGate (Programmable.answer
      (GlobalLayout.layout P Sid) {tables := unpack (bank s).lookup}))
    pure ((),s))

end EchoOT.BatchOT.Global.AuthenticatedShadow
