import EchoOT.BatchOT.Global.AuthenticatedTables
import EchoOT.BatchOT.Global.WriteExecution

/-! # Direct authenticated setup steps in the native OT machine -/

noncomputable section

namespace EchoOT.BatchOT.Global.AuthenticatedSetupSteps

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Caller Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open EchoOT.BatchOTq AuthenticatedLayout

variable {P : Params} {Sid In Out NQ NR AQ AR : Type}
  [Session Sid] [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed]
  {O : ℕ → Type} {LP : ℕ → Fin 2 × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}

variable (π : QGlobalProtocol 2 In Out NQ NR (fun k => Stamped (Position Sid 2) (SetupL P Sid k))
    (Stamped (Position Sid 2) (SetupR P)) O LP LN)
  (A : QGlobalExecAdversary 2 In Out NQ NR AQ AR (fun k => Stamped (Position Sid 2) (SetupL P Sid k))
    (Stamped (Position Sid 2) (SetupR P)) LP LN LA)
  (k : ℕ) (C : Finset (Fin 2))

/-- A direct evaluation on the native closed machine acts once on its lent wires and
keeps the states of the adversary, protocol and setup. Its answer includes all writes. -/
theorem handle_eval (c : Caller (Position Sid 2)) (u : (A k C).State × (π k C).State)
    (g : Quantum.ProgrammableRO.State Sid (Value (P := P))) :
    (((qgExecMachine (nativeSetup P Sid) π A k C).handle (.inr (c, .eval))).run (u, g)) = (do
      WriteExecution.evalOn Function.Embedding.inr
        (xorGate (Programmable.answer (GlobalLayout.layout P Sid) {tables := unpack g.lookup}))
      pure ((), (u, g))) := by
  rw [← answer_lookup]
  rfl

/-- A direct stamped program request updates only the setup. Its reply and successor
are those of the native programming operation, including for unauthorized stamps. -/
theorem handle_program (c : Caller (Position Sid 2)) (w : Writes (Value (P := P)))
    (u : (A k C).State × (π k C).State) (g : Quantum.ProgrammableRO.State Sid (Value (P := P))) :
    (((qgExecMachine (nativeSetup P Sid) π A k C).handle (.inr (c, .program w))).run (u, g)) =
      pure ((g.program c w).1, (u, (g.program c w).2)) := rfl

end EchoOT.BatchOT.Global.AuthenticatedSetupSteps
