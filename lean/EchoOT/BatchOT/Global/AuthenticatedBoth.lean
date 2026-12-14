import EchoOT.BatchOT.Global.AuthenticatedReal
import EchoOT.BatchOT.Global.AuthenticatedForward
import EchoOT.BatchOT.Global.AuthenticatedAbsorbSimulator

/-! # Exact authenticated OT when both parties are corrupt -/

noncomputable section

namespace EchoOT.BatchOT.Global.AuthenticatedBoth

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside outside Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open EchoOT.BatchOT EchoOT.BatchOTq AuthenticatedLayout AuthenticatedAbsorb
open ReceiverRuntime (Schedule)

variable {P : Params} {Sid : Type} [Session Sid]

private abbrev Mail (P : Params) := Option (FS.Message P) × Option (FS.Message P)

private def step (q : Schedule P) (s : Mail P) : Option (FS.Message P) × Mail P :=
  match q with
  | .deliver _ => (none, s)
  | .read i => (if i = 0 then s.1 else s.2, s)
  | .inject i m => (none, if i = 0 then (some m, s.2) else (s.1, some m))

private abbrev RelayIn (P : Params) := RoutedNetQ 2 (BatchInput P) (Schedule P)
private abbrev RelayOut (P : Params) := RoutedNetR (OTOutput P.Output) (Option (FS.Message P))
private abbrev RelayL (P : Params) (k : ℕ) := Sum.elim (ReceiverReal.PL P k) (ReceiverReal.NL P k)

/-- At full corruption the simulator retains the two injected-message mailboxes.
It answers the routed protocol calls locally while the outer caller keeps its authenticated
access to the same shared setup. -/
def relay (target : Sid) :
    Quantum.GlobalPort.ScopedAdv 2 (held target 2) Position.party (BatchInput P) (OTOutput P.Output)
      (AuthenticatedForward.Back P) AuthenticatedForward.Reply (RelayIn P) (RelayOut P)
      (SetupL P Sid) (SetupR P) (ReceiverReal.PL P) (AuthenticatedForward.BackL P) (RelayL P) where
  Reg _ := ReceiverReal.Reg P Sid
  machine _ _ := {
    State := Mail P
    init := pure (none, none)
    handle
      | .inl _ => fun s => pure (.inl none, s)
      | .inr q => fun s => pure (Prod.map Sum.inr id (step q s)) }

variable [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private abbrev real (target : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (k : ℕ) :=
  (front (AuthenticatedReal.protocol target encS keyS) Finset.univ k).comp (nativeSetup P Sid k)

private abbrev ideal (target : Sid) (k : ℕ) :=
  ((outer (relay (P := P) target) Finset.univ k).comp
    (front (AuthenticatedForward.protocol (P := P) target) Finset.univ k)).comp (nativeSetup P Sid k)

private def mail (s : OTReal.Local P) : Mail P := (s.sender.fromSender, s.sender.fromReceiver)

private def project (target : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (k : ℕ) (s : (real target encS keyS k).State) : (ideal (P := P) target k).State :=
  ((mail s.1, {}), s.2)

private def wires (P : Params) (Sid : Type) [Session Sid] :
    ReceiverReal.Reg P Sid ⊕ Empty ≃ (ReceiverReal.Reg P Sid ⊕ Empty) ⊕ Empty :=
  (Equiv.sumEmpty _ Empty).symm

private theorem init_project (target : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (k : ℕ) :
    (ideal (P := P) target k).init.eval =
      (real target encS keyS k).init.eval.map (project target encS keyS k) := by
  rw [QMachine.comp_init_eval (front (AuthenticatedReal.protocol target encS keyS) Finset.univ k),
    QMachine.comp_init_eval ((outer (relay (P := P) target) Finset.univ k).comp
      (front (AuthenticatedForward.protocol (P := P) target) Finset.univ k)),
    PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext g
  rw [QMachine.comp_init_eval (outer (relay (P := P) target) Finset.univ k), PMF.map_comp]
  change PMF.map (·, g) ((pure ({} : BatchState P) : ProbComp _).eval.bind fun st =>
      (pure ((none, none) : Mail P) : ProbComp _).eval.map (·, st)) =
    ((do
      let r ← recvCoinsS P keyS
      let s ← sendCoinsS P encS
      return ({sender := ⟨s, none, none, false, none, none⟩, r} : OTReal.Local P)) : ProbComp _).eval.map
      (fun s => ((mail s, ({} : BatchState P)), g))
  simp only [ProbComp.eval_pure, ProbComp.eval_bind, PMF.pure_bind, PMF.pure_map,
    PMF.map_bind, mail, PMF.bind_const]

private theorem step_project (target : Sid) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (k : ℕ) :
    ∀ q s, (fun x => (x.1, project target encS keyS k x.2)) <$>
      ((QMachine.place (real target encS keyS k) (wires P Sid)).handle q).run s =
      ((ideal (P := P) target k).handle q).run (project target encS keyS k s) := by
  rintro ((⟨i, x⟩ | ⟨i, x⟩ | q) | ⟨c, _ | w⟩) ⟨s, g⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · cases q with
    | deliver i | read i | inject i _ => fin_cases i <;> rfl
  · rfl
  · rfl

/-- The native real and relay/ideal backends agree for every adaptive joint caller and
reference. The projection keeps the live setup state as well as the two mailboxes. -/
theorem run_eq (target : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (k : ℕ) :
    QMachine.RunEq (real target encS keyS k) (ideal (P := P) target k) :=
  QMachine.runEq_of_place (wires P Sid) (project target encS keyS k)
    (init_project target encS keyS k) (step_project target encS keyS k)

/-- Exact native execution with every authenticated adversary and environment at full
corruption. Adversary and environment setup requests still go to the live resource. -/
theorem exactExecution {AQ AR : Type} {LA : ℕ → AQ → Type} (target : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (A : Quantum.GlobalPort.ScopedAdv 2 (held target 2) Position.party
      (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P)) AQ AR
      (SetupL P Sid) (SetupR P) (ReceiverReal.PL P) (ReceiverReal.NL P) LA)
    (Z : QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) AQ AR
      (fun k => Inside (outside (held target 2) Position.party Finset.univ) (SetupL P Sid k))
      (Inside (outside (held target 2) Position.party Finset.univ) (SetupR P)) (ReceiverReal.PL P) LA)
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedReal.protocol target encS keyS)
        A Finset.univ Z k z =
      Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol (P := P) target)
        (compSim A (relay target)) Finset.univ Z k z := by
  rw [AuthenticatedAbsorb.exec_eq (nativeSetup P Sid), AuthenticatedAbsorb.exec_compSim]
  change _ = (ideal (P := P) target k).run
    (Quantum.GlobalPort.bindEnv (outside (held target 2) Position.party Finset.univ)
      (scopedJoint A Finset.univ Z) k z) ((joint A Finset.univ Z).init k z)
  rw [bindEnv_scopedJoint A Finset.univ Z k z]
  exact run_eq target encS keyS k (joint A Finset.univ Z k z) ((joint A Finset.univ Z).init k z)

end EchoOT.BatchOT.Global.AuthenticatedBoth
