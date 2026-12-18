module

public import QromOT.Grouped.Simulator
public import CslibFrontier.Crypto.Protocols.UC.Quantum.MachineEquivalence
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Invariant

/-! # Exact authenticated execution with two corrupt parties -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding.Both

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOTq QromOT.BatchOT.Global.AuthenticatedAbsorb

set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1400000
variable {P : Params} {S : Shape P} {Sid AQ AR : Type} {LA : ℕ → AQ → Type}
  [LocalCodec S.codec] [Nonempty S.codec.Random] [Nonempty P.OutSeed] [Nonempty S.D]
  [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  [Fintype Sid] [DecidableEq Sid] [∀ x, Nonempty (S.Value x)]
  (E : S.Encoding Sid) (sid : Sid) (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins) (k : ℕ)

private abbrev left :=
  (front (E.real sid enc key) Finset.univ k).comp (E.setup k)

private abbrev right :=
  ((outer (E.controller sid enc key) Finset.univ k).comp
    (front (E.ideal sid) Finset.univ k)).comp (E.setup k)

private def mail (s : S.Memory) : Mail S := (s.fromSender,s.fromReceiver)

private def project (s : (left E sid enc key k).State) : (right E sid enc key k).State :=
  ((mail s.1, {}), s.2)

private def wires : E.Scratch ⊕ Empty ≃ (E.Scratch ⊕ Empty) ⊕ Empty :=
  (Equiv.sumEmpty _ Empty).symm

private theorem init_project :
    (right E sid enc key k).init.eval =
      (left E sid enc key k).init.eval.map (project E sid enc key k) := by
  rw [QMachine.comp_init_eval (front (E.real sid enc key) Finset.univ k),
    QMachine.comp_init_eval ((outer (E.controller sid enc key) Finset.univ k).comp
      (front (E.ideal sid) Finset.univ k)),
    PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext g
  rw [QMachine.comp_init_eval (outer (E.controller sid enc key) Finset.univ k), PMF.map_comp]
  change PMF.map (·, g) ((pure ({} : BatchState P) : ProbComp _).eval.bind fun st =>
      (pure ((none, none) : Mail S) : ProbComp _).eval.map (·, st)) =
    ((do
      let r ← S.receiverCoins key
      let s ← S.senderCoins enc
      return ({r,s} : S.Memory)) : ProbComp _).eval.map
      (fun s => ((mail s, ({} : BatchState P)), g))
  simp only [ProbComp.eval_pure, ProbComp.eval_bind, PMF.pure_bind, PMF.pure_map,
    PMF.map_bind, mail, PMF.bind_const]

private theorem step_project :
    ∀ q s, (fun x => (x.1, project E sid enc key k x.2)) <$>
      ((QMachine.place (left E sid enc key k) (wires E)).handle q).run s =
      ((right E sid enc key k).handle q).run (project E sid enc key k s) := by
  rintro ((⟨i, x⟩ | ⟨i, x⟩ | q) | ⟨c, _ | w⟩) ⟨s, g⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · cases q with
    | deliver i | read i | inject i _ => fin_cases i <;> rfl
  · rfl
  · rfl

private theorem run_eq : QMachine.RunEq (left E sid enc key k) (right E sid enc key k) :=
  QMachine.runEq_of_place (wires E) (project E sid enc key k)
    (init_project E sid enc key k) (step_project E sid enc key k)

/-- The projection retains exactly both mailboxes and the live global resource.
The caller keeps its original quantum register and advice. -/
theorem exactExecution (A : E.RealAdv sid AQ AR LA)
    (Z : E.Caller sid Finset.univ AQ AR LA) (z : List Bool) :
    Quantum.GlobalPort.exec E.setup (E.real sid enc key) A Finset.univ Z k z =
      Quantum.GlobalPort.exec E.setup (E.ideal sid)
        (E.simulator sid enc key A) Finset.univ Z k z := by
  unfold simulator
  rw [exec_eq E.setup, Global.AuthenticatedAbsorb.exec_compSim]
  change _ = (right E sid enc key k).run
    (Quantum.GlobalPort.bindEnv (outside (held sid 2) Position.party Finset.univ)
      (scopedJoint A Finset.univ Z) k z) ((joint A Finset.univ Z).init k z)
  rw [bindEnv_scopedJoint A Finset.univ Z k z]
  exact run_eq E sid enc key k (joint A Finset.univ Z k z) ((joint A Finset.univ Z).init k z)

end QromOT.BatchOT.Grouped.Shape.Encoding.Both
