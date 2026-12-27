module

public import QromOT.Grouped.EightEndpoints
public import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Invariant

/-! # Exact authenticated execution with two corrupt parties -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Both

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOT.Global.AuthenticatedAbsorb

set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1400000
variable {S : Suite} {Sid AQ AR : Type} {LA : ℕ → AQ → Type}
  [Fintype Sid] [DecidableEq Sid]
  (E : S.Encoding Sid) (sid : Sid) (enc : ProbComp Coins) (key : ProbComp S.SK) (k : ℕ)

abbrev Mail (S : Suite) := Option S.Message × Option S.Message

def route (q : S.Schedule) (s : Mail S) : Option S.Message × Mail S :=
  match q with
  | .deliver _ => (none,s)
  | .read i => (if i = 0 then s.1 else s.2,s)
  | .inject i m => (none,if i = 0 then (some m,s.2) else (s.1,some m))

/-- A mailbox simulator for the fully corrupted execution only. -/
def mailbox : E.Controller sid where
  Reg _ := E.Scratch
  machine _ _ := {
    State := Mail S
    init := pure (none,none)
    handle
      | .inl _ => fun m => pure (.inl none,m)
      | .inr q => fun m => pure (Prod.map Sum.inr id (route q m)) }

private abbrev left :=
  (front (E.real sid enc key) Finset.univ k).comp (E.setup k)

private abbrev right :=
  ((outer (mailbox E sid) Finset.univ k).comp
    (front (E.ideal sid) Finset.univ k)).comp (E.setup k)

private def mail (s : S.Memory) : Mail S := (s.fromSender,s.fromReceiver)

private def project (s : (left E sid enc key k).State) : (right E sid k).State :=
  ((mail s.1, {}), s.2)

private def wires : E.Scratch ⊕ Empty ≃ (E.Scratch ⊕ Empty) ⊕ Empty :=
  (Equiv.sumEmpty _ Empty).symm

private theorem init_project :
    (right E sid k).init.eval =
      (left E sid enc key k).init.eval.map (project E sid enc key k) := by
  rw [QMachine.comp_init_eval (front (E.real sid enc key) Finset.univ k),
    QMachine.comp_init_eval ((outer (mailbox E sid) Finset.univ k).comp
      (front (E.ideal sid) Finset.univ k)),
    PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext g
  rw [QMachine.comp_init_eval (outer (mailbox E sid) Finset.univ k), PMF.map_comp]
  change PMF.map (·, g) ((pure ({} : IdealState S) : ProbComp _).eval.bind fun st =>
      (pure ((none, none) : Mail S) : ProbComp _).eval.map (·, st)) =
    (initial enc key).eval.map (fun s => ((mail s, ({} : IdealState S)), g))
  simp only [initial,ProbComp.eval_pure,ProbComp.eval_bind,PMF.pure_bind,PMF.pure_map,
    PMF.map_bind,mail,PMF.bind_const]

private theorem step_project :
    ∀ q s, (fun x => (x.1, project E sid enc key k x.2)) <$>
      ((QMachine.place (left E sid enc key k) (wires E)).handle q).run s =
      ((right E sid k).handle q).run (project E sid enc key k s) := by
  rintro ((⟨i, x⟩ | ⟨i, x⟩ | q) | ⟨c, _ | w⟩) ⟨s, g⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · cases q with
    | deliver i | read i | inject i _ => fin_cases i <;> rfl
  · rfl
  · rfl

private theorem run_eq : QMachine.RunEq (left E sid enc key k) (right E sid k) :=
  QMachine.runEq_of_place (wires E) (project E sid enc key k)
    (init_project E sid enc key k) (step_project E sid enc key k)

/-- The projection retains exactly both mailboxes and the live global resource.
The caller keeps its original quantum register and advice. -/
theorem exactExecution (A : E.RealAdv sid AQ AR LA)
    (Z : E.Caller sid Finset.univ AQ AR LA) (z : List Bool) :
    Quantum.GlobalPort.exec E.setup (E.real sid enc key) A Finset.univ Z k z =
      Quantum.GlobalPort.exec E.setup (E.ideal sid)
        (Global.AuthenticatedAbsorb.compSim A (mailbox E sid)) Finset.univ Z k z := by
  rw [exec_eq E.setup, Global.AuthenticatedAbsorb.exec_compSim]
  change _ = (right E sid k).run
    (Quantum.GlobalPort.bindEnv (outside (held sid 2) Position.party Finset.univ)
      (scopedJoint A Finset.univ Z) k z) ((joint A Finset.univ Z).init k z)
  rw [bindEnv_scopedJoint A Finset.univ Z k z]
  exact run_eq E sid enc key k (joint A Finset.univ Z k z) ((joint A Finset.univ Z).init k z)

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Both
