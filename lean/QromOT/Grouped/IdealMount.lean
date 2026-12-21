import QromOT.Grouped.Front
import QromOT.Grouped.IdealState
import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence

/-! # Interpreting the ideal controller on the live wrapped OT and setup -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped access)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State held)
open QromOT.BatchOTq QromOT.BatchOT.Global.AuthenticatedAbsorb
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1700000

variable {P : Params} {S : Shape P} {Sid W Ref α : Type}
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2)) (k : ℕ)
  [∀ x, Nonempty (S.Value x)] [Fintype Sid] [DecidableEq Sid]

abbrev wrapped :=
  QMachine.place ((front (E.ideal sid) C k).comp (E.setup k)) (Equiv.sumEmpty Empty Empty)

abbrev under (e : Empty ↪ W) := (E.wrapped sid C k).below E.Scratch (Quantum.resolve e)

def instr (j : S.Address ⊕ Sim.Net S) :=
  ProbOracleComp.simulate (liftNetImportsWithG (n := 2) (In := BatchInput P)
    (Out := OTOutput P.Output) (LP := LP P))
    (ProbOracleComp.simulate (Quantum.GlobalPort.stamp
      (R := netSpec (Sim.Net S) (Sim.Answer P)) (B := setupR S)
      (K := Sum.elim (LP P) (Sim.BackL S k)) (L := E.setupL k)
      (access (held sid 2) Position.party C)) (E.physical sid C j))

variable (e : Empty ↪ W) (w : Sim.World S Sid)

omit [Fintype Sid] [DecidableEq Sid] in
theorem instr_law (p : Sim.Code S α) :
    ProbOracleComp.simulate (liftNetImportsWithG (n := 2) (In := BatchInput P)
      (Out := OTOutput P.Output) (LP := LP P))
      (ProbOracleComp.simulate (Quantum.GlobalPort.stamp
        (R := netSpec (Sim.Net S) (Sim.Answer P)) (B := setupR S)
        (K := Sum.elim (LP P) (Sim.BackL S k)) (L := E.setupL k)
        (access (held sid 2) Position.party C)) (ProbOracleComp.simulate (E.physical sid C) p)) =
      ProbOracleComp.simulate (E.instr sid C k) p := by
  erw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  congr 1
  funext q
  unfold instr
  erw [ProbOracleComp.simulate_simulate]

theorem instr_read (x : S.Address) :
    (E.under sid C k e).runFrom (E.instr sid C k (.inl x)) w =
      (fun a => (a,w)) <$> E.load sid w.2 W x := by rfl

theorem instr_net (a : Sim.Net S) :
    (E.under sid C k e).runFrom (E.instr sid C k (.inr a)) w =
      pure (Sim.dispatch sid C a w) := by
  rcases a with ⟨i,x⟩ | q | ws
  · have casesC : C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = Finset.univ := by revert C; decide
    rcases casesC with rfl|rfl|rfl|rfl <;> fin_cases i <;> rfl
  · rfl
  · rfl

end QromOT.BatchOT.Grouped.Shape.Encoding
