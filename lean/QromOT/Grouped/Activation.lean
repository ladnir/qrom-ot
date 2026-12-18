import QromOT.Grouped.Resolve
import QromOT.Grouped.Flat

/-! # Network activations with authenticated global oracle access -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Caller Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global

variable {P : Params} {S : Shape P} {Sid : Type}
  (E : S.Encoding Sid) (sid : Sid) (st : State Sid S.Value)
  [∀ x, Nonempty (S.Value x)]

section Public
variable [DecidableEq Sid] [Fintype Sid] {In Out NQ NR AQ AR : Type}
  {O : ℕ → Type} {LP : ℕ → Fin 2 × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}
  (π : QGlobalProtocol 2 In Out NQ NR (fun k => Stamped (Position Sid 2) (E.setupL k))
    (Stamped (Position Sid 2) (setupR S)) O LP LN)
  (A : QGlobalExecAdversary 2 In Out NQ NR AQ AR
    (fun k => Stamped (Position Sid 2) (E.setupL k)) (Stamped (Position Sid 2) (setupR S)) LP LN LA)
  (k : ℕ) (C : Finset (Fin 2))

/-- Direct public evaluation on arbitrary borrowed wires, including before
the first input and after completion. Only the oracle gate is executed. -/
theorem handle_eval (c : Caller (Position Sid 2)) (u : (A k C).State × (π k C).State) :
    (((qgExecMachine E.setup π A k C).handle (.inr (c, .eval))).run (u, st)) = (do
      WriteExecution.evalOn Function.Embedding.inr
        (xorGate (PadSwap.answer (E.decodePad sid) E.encPad (pads sid st) (E.rest sid st)))
      pure ((), (u, st))) := by
  rw [← E.answer_eq]
  rfl

theorem handle_program (c : Caller (Position Sid 2)) (w : Writes S.Value)
    (u : (A k C).State × (π k C).State) :
    (((qgExecMachine E.setup π A k C).handle (.inr (c, .program w))).run (u, st)) =
      pure ((st.program c w).1, (u, (st.program c w).2)) := rfl

end Public

variable [LocalCodec S.codec] [Nonempty S.codec.Random] [Nonempty P.OutSeed]
  [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Resolve an entire network activation, with initial zero scratch and an
arbitrary joint state of every other wire and the reference system. -/
theorem real_activation (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)
    (k : ℕ) (C : Finset (Fin 2)) (q : S.Schedule) (mem : S.Memory)
    {m : ℕ} {R : Type} [Fintype R] [DecidableEq R] (ρ : DeviceState m R Unit) :
    ProbOracleComp.runWith (closedHandler (Fin (m + E.Width)))
      (ProbOracleComp.simulate (E.resolve sid st m)
        (((E.real sid enc key k C).handle (.inr q)).run mem)) (zeroExtend ρ E.Width) =
      PMF.pure (networkAt (localTable sid st) C q mem,zeroExtend ρ E.Width) :=
  E.reads_joint sid st (active q) _ _ (network_returns (localTable sid st) C q mem) ρ

end QromOT.BatchOT.Grouped.Shape.Encoding
