import QromOT.Grouped.RealRun

/-! # The full wrapped ideal experiment in the normal form -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq QromOT.BatchOT.Global.AuthenticatedAbsorb
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1700000

variable {P : Params} {S : Shape P} {Sid W Ref M α : Type}
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2)) (k : ℕ)
  [DecidableEq Sid] (init : ProbComp M) (step : S.Schedule → M → Sim.Code S (Option S.Message × M))

def plainIdeal : Model S Sid (M × Sim.World S Sid) where
  oracle s := s.2.2
  update s g := (s.1,s.2.1,g)
  classical
    | .inl (i,x) => fun (m,b,g) =>
      let y := if i ∈ C then (none,b) else inputStep i x b
      PMF.pure (y.1,m,y.2,g)
    | .inr (.inl _) => fun s => PMF.pure (.inl none,s)
    | .inr (.inr q) => fun (m,w) =>
      (ProbOracleComp.runWith (Sim.interpret sid C) (step q m) w).map
        fun x => (.inr x.1.1,x.1.2,x.2)

variable [Wires W] [Fintype Ref] [DecidableEq Ref] [Fintype Sid] [∀ x, Nonempty (S.Value x)]

theorem ideal_backend_run (Y : E.CallerProgram W α) (ρ : Device W Ref) :
    (E.idealBackend sid C k init step).run Y ρ =
      E.play (plainIdeal sid C step) (E.idealBackend sid C k init step).init.eval Y ρ := by
  apply from_classical
  · constructor <;> intros <;> rfl
  rintro (⟨i,x⟩ | ⟨i,x⟩ | q) e ⟨m,w⟩ d
  · change _ = (PMF.pure _).map _
    apply plain_reply
    rcases splitC C with rfl | rfl | rfl | rfl <;> fin_cases i <;> rfl
  · change _ = (PMF.pure _).map _
    apply plain_reply
    rfl
  · erw [closed_ideal]
    unfold plainIdeal
    erw [PMF.map_comp]
    rfl

theorem ideal_unplaced (Y : E.CallerProgram W α) (ρ : Device W Ref) :
    (((outer (E.server sid init step) C k).comp (front (E.ideal sid) C k)).comp (E.setup k)).run Y ρ =
      E.play (plainIdeal sid C step) (E.idealBackend sid C k init step).init.eval Y ρ := by
  rw [QMachine.run_comp_assoc]
  refine Eq.trans ?_ (ideal_backend_run E sid C k init step Y ρ)
  exact (QMachine.RunEq.comp (QMachine.place_run ((front (E.ideal sid) C k).comp (E.setup k))
    (Equiv.sumEmpty Empty Empty)) (outer (E.server sid init step) C k) Y ρ).symm

end QromOT.BatchOT.Grouped.Shape.Encoding
