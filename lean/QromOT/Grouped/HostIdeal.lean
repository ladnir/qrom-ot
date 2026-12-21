import QromOT.Grouped.MountedProgram

/-! # The hosted simulator and the live authenticated resource -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (access)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOTq QromOT.BatchOT.Global.AuthenticatedAbsorb
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1300000

variable {P : Params} {S : Shape P} {Sid W Ref M : Type}
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2)) (k : ℕ)
  [∀ x, Nonempty (S.Value x)] [Fintype Sid] [DecidableEq Sid]
  (init : ProbComp M) (step : S.Schedule → M → Sim.Code S (Option S.Message × M))

def server : E.Controller sid where
  Reg _ := E.Scratch
  machine _ C := E.serve sid C init step

abbrev idealBackend := (outer (E.server sid init step) C k).comp (E.wrapped sid C k)

variable (e : Empty ↪ W) (q : S.Schedule) (m : M) (w : Sim.World S Sid)

set_option backward.isDefEq.respectTransparency false in
theorem host_ideal :
    ((((E.idealBackend sid C k init step).host W).handle
      (.inr ⟨.inl (.inr (.inr q)),e⟩)).run (m,w)) =
      (fun x => (Sum.inr x.1.1,x.1.2,x.2)) <$>
        (E.under sid C k e).runFrom
          (ProbOracleComp.simulate (E.instr sid C k) (step q m)) w := by
  erw [QMachine.host_comp_handle_inr,QMachine.gLiftAdversary_handle_adv]
  simp only [server, Quantum.GlobalPort.routeAccess, Quantum.GlobalPort.bindAdv,
    Quantum.GlobalPort.bindRight, Quantum.GlobalPort.simulatePorts, serve, StateT.run,
    ProbOracleComp.simulate_map]
  erw [Machine.runFrom_map,instr_law]
  rw [Functor.map_map]
  rfl

variable [Wires W] [Fintype Ref] [DecidableEq Ref]

theorem closed_ideal (ρ : DeviceState (Wires.card W) Ref Unit) :
    (E.idealBackend sid C k init step).closedCall W Ref (.inr ⟨.inl (.inr (.inr q)),e⟩)
      ((m,w),zeroExtend ρ E.Width) =
    (ProbOracleComp.runWith (Sim.interpret sid C) (step q m) w).map fun x =>
      (Sum.inr x.1.1,(x.1.2,x.2),zeroExtend ρ E.Width) := by
  unfold QMachine.closedCall
  erw [host_ideal,ProbOracleComp.runWith_map, ideal_run,PMF.map_comp,PMF.map_comp]
  rfl

end QromOT.BatchOT.Grouped.Shape.Encoding
