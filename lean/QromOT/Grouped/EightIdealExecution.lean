import QromOT.Grouped.EightSimulator
import QromOT.Grouped.MountedProgram
import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence

/-! # Interpreting the ideal controller on the live wrapped OT and setup -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped access)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State held)
open QromOT.BatchOT.Grouped.Eight.Protocol QromOT.BatchOT.Global.AuthenticatedAbsorb
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1700000

variable {S : Suite} {Sid W Ref α : Type}
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2)) (k : ℕ)
  [Fintype Sid] [DecidableEq Sid]

abbrev wrapped :=
  QMachine.place ((front (E.ideal sid) C k).comp (E.setup k)) (Equiv.sumEmpty Empty Empty)

abbrev under (e : Empty ↪ W) := (E.wrapped sid C k).below E.Scratch (Quantum.resolve e)

def instr (j : S.Address ⊕ Sim.Net S) :=
  ProbOracleComp.simulate (liftNetImportsWithG (n := 2) (In := S.Request)
    (Out := S.Result) (LP := LP S))
    (ProbOracleComp.simulate (Quantum.GlobalPort.stamp
      (R := netSpec (Sim.Net S) (Sim.Answer S)) (B := setupR S)
      (K := Sum.elim (LP S) (Sim.BackL S k)) (L := E.setupL k)
      (access (held sid 2) Position.party C)) (E.physical sid C j))

variable (e : Empty ↪ W) (w : Sim.World S Sid)

omit [Fintype Sid] [DecidableEq Sid] in
theorem instr_law (p : Sim.Code S α) :
    ProbOracleComp.simulate (liftNetImportsWithG (n := 2) (In := S.Request)
      (Out := S.Result) (LP := LP S))
      (ProbOracleComp.simulate (Quantum.GlobalPort.stamp
        (R := netSpec (Sim.Net S) (Sim.Answer S)) (B := setupR S)
        (K := Sum.elim (LP S) (Sim.BackL S k)) (L := E.setupL k)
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

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000

variable {S : Suite} {Sid W Ref α : Type}
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2)) (k : ℕ)
  [Fintype Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref] (e : Empty ↪ W)
  (w : Sim.World S Sid) (ρ : DeviceState (Wires.card W) Ref Unit)

theorem ideal_run (p : Sim.Code S α) :
    ProbOracleComp.runWith (closedHandler (W ⊕ E.RealW))
      ((E.under sid C k e).runFrom (ProbOracleComp.simulate (E.instr sid C k) p) w)
      (zeroExtend ρ E.Width) =
      (ProbOracleComp.runWith (Sim.interpret sid C) p w).map (·,zeroExtend ρ E.Width) := by
  apply QromOT.BatchOT.Grouped.Shape.Encoding.mount_run
  rintro (x|a) st
  · erw [instr_read,ProbOracleComp.runWith_map,load_run]
    simp [Sim.interpret]
    erw [PMF.pure_map]
    rfl
  · erw [instr_net,ProbOracleComp.runWith_pure]
    simp [Sim.interpret]
    erw [PMF.pure_map]

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (access)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOT.Grouped.Eight.Protocol QromOT.BatchOT.Global.AuthenticatedAbsorb
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1300000

variable {S : Suite} {Sid W Ref M : Type}
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2)) (k : ℕ)
  [Fintype Sid] [DecidableEq Sid]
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

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Grouped.Eight.Protocol QromOT.BatchOT.Global.AuthenticatedAbsorb
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1700000

variable {S : Suite} {Sid W Ref M α : Type}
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

variable [Wires W] [Fintype Ref] [DecidableEq Ref] [Fintype Sid]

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

theorem ideal_init :
    (E.idealBackend sid C k init step).init.eval = (E.setup 0).init.eval.bind fun g =>
      init.eval.map fun m => (m,({} : IdealState S),g) := by
  unfold idealBackend
  rw [QMachine.comp_init_eval]
  change (((front (E.ideal sid) C k).comp (E.setup k)).init.eval.bind fun w =>
    init.eval.map (·,w)) = _
  rw [QMachine.comp_init_eval,PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun g => ?_)
  change (((pure ({} : IdealState S) : ProbComp _).eval.map (·,g)).bind fun w =>
    init.eval.map (·,w)) = _
  rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]


/-- The same linked caller interacts with the actual ideal OT and the
programming forwarder. This holds for arbitrary adaptive controller code. -/
theorem ideal_exec {AQ AR : Type} {LA : ℕ → AQ → Type}
    (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid C AQ AR LA) (z : List Bool) :
    Quantum.GlobalPort.exec E.setup (E.ideal sid)
        (Global.AuthenticatedAbsorb.compSim A (E.server sid init step)) C Z k z =
      E.play (plainIdeal sid C step)
        ((E.setup 0).init.eval.bind fun g => init.eval.map fun m => (m,{},g))
        (joint A C Z k z) ((joint A C Z).init k z) := by
  rw [Global.AuthenticatedAbsorb.exec_compSim]
  change (((outer (E.server sid init step) C k).comp (front (E.ideal sid) C k)).comp
    (E.setup k)).run (Quantum.GlobalPort.bindEnv
      (Cslib.Crypto.Protocols.UC.GlobalPort.outside
        (Quantum.ProgrammableRO.held sid 2) Cslib.Crypto.Protocols.UC.ProgrammableRO.Position.party C)
      (scopedJoint A C Z) k z) ((joint A C Z).init k z) = _
  rw [bindEnv_scopedJoint A C Z k z]
  refine Eq.trans (ideal_unplaced E sid C k init step _ _) ?_
  rw [ideal_init]
  rfl

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
