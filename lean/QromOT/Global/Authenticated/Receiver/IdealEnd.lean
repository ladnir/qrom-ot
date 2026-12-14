import QromOT.Global.Authenticated.Receiver.ReplayScoped
import QromOT.Global.Oracle.AuthNativeReceiverLaw

/-! # The authenticated receiver's ideal simulator and its legacy execution -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.AuthReceiverIdealEnd

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Caller outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOTq Compact AuthenticatedLayout AuthReceiverReplay
open AuthReceiverReplayMatch AuthReceiverReplayCaller AuthReceiverReplayLegacy
open AuthNativeReceiver (ok repr kernel)

variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

def oldStart (T : Sid → FixedTables.Tables P) (m : ReceiverCore.Memory P) : OldIdealState P Sid :=
  ((ReceiverIdealExecution.startMemory m,{}),T)

def startBank (T : Sid → FixedTables.Tables P) : AuthReceiverReplay.Bank P Sid :=
  ⟨readTables T, Cslib.Crypto.Protocols.UC.ProgrammableRO.empty⟩

def start (T : Sid → FixedTables.Tables P) (m : ReceiverCore.Memory P) :
    OldIdealState P Sid × AuthReceiverReplay.Bank P Sid := (oldStart T m,startBank T)

def initial (encS : ProbComp P.EncCoins) : PMF (OldIdealState P Sid × AuthReceiverReplay.Bank P Sid) :=
  (Programmable.independentTables P Sid).eval.bind fun T =>
    (ReceiverCore.controller encS).init.eval.map (start T)

theorem initial_eq (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ) :
    (AuthenticatedIdealPrefix.core sid encS k).init.eval = (initial (Sid := Sid) encS).map repr := by
  erw [qgExecMachine_init]
  change ((do
      let g ← (nativeSetup P Sid k).init
      let ot ← pure ({} : BatchState P)
      let mem ← (fun m => (⟨m,none⟩ : ReceiverRuntime.Memory P)) <$> (ReceiverCore.controller encS).init
      pure ((mem,ot),g)) : ProbComp (AuthenticatedIdealPrefix.State P Sid)).eval = _
  rw [ProbComp.eval_bind, native_init, PMF.bind_map]
  simp only [initial, PMF.map_bind, PMF.map_comp, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  apply congrArg (PMF.bind _)
  funext T
  simp only [ProbComp.eval_map, PMF.map, Function.comp_def]
  simp only [ReceiverCore.controller, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rfl

omit [Session Sid] [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]
  [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem valid_start (T : Sid → FixedTables.Tables P) (m : ReceiverCore.Memory P) :
    ReceiverIdealSteps.valid (oldStart T m).1 := fun _ => rfl

omit [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]
  [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem oldBank_start (sid : Sid) (T : Sid → FixedTables.Tables P) (m : ReceiverCore.Memory P) :
    idealBank sid (oldStart T m) = startBank T := by
  unfold idealBank oldStart
  rw [ReceiverIdealSteps.setupOf_initial _ _ _ rfl]
  rfl

theorem initial_ok (sid : Sid) (encS : ProbComp P.EncCoins)
    (st : OldIdealState P Sid × AuthReceiverReplay.Bank P Sid) (hs : st ∈ (initial encS).support) :
    ok sid st := by
  obtain ⟨T,_,hm⟩ := (PMF.mem_support_bind_iff ..).mp hs
  obtain ⟨m,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hm
  refine ⟨valid_start T m, ?_⟩
  change unpack (startBank T).lookup sid = (ReceiverIdealSteps.setupOf T sid _).tables sid
  rw [ReceiverIdealSteps.setupOf_initial _ _ _ rfl]
  change unpack (readTables T) sid = T sid
  rw [unpack_read]

omit [Session Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]
  [Nonempty P.Salt] [Nonempty P.OutSalt] in
theorem lookup_outside (sid : Sid) (c : Caller (Position Sid 2))
    (hc : c ∈ outside (held sid 2) Position.party ({1} : Finset (Fin 2)))
    (w : Writes (Value (P := P))) (g : AuthReceiverReplay.Bank P Sid) (x : Key P) :
    (g.program c w).2.lookup (sid,x) = g.lookup (sid,x) := by
  rcases c with _ | _ | ⟨t, _ | i⟩
  · rfl
  · rfl
  · have hs : sid ≠ t := by
      rintro rfl
      exact (Quantum.ProgrammableRO.controller_private sid ({1} : Finset (Fin 2))).2 hc
    rw [Quantum.ProgrammableRO.State.lookup_program, ite_eq_right hs]
  · rfl

set_option maxHeartbeats 1000000 in
theorem setup (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ) :
    ScopedSetupLaws (AuthenticatedIdealPrefix.core sid encS k) repr sid {1} (ok sid) := by
  constructor
  · intro c u g _
    have h := AuthenticatedSetupSteps.handle_eval (AuthenticatedForward.boundProtocol (P := P) sid)
      (Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.core sid encS)) k {1} c u.1 g
    rw [← answer_lookup] at h
    exact h
  · intro c w u g _
    exact AuthenticatedSetupSteps.handle_program (AuthenticatedForward.boundProtocol (P := P) sid)
      (Quantum.GlobalPort.routeAccess (AuthenticatedReceiver.core sid encS)) k {1} c w u.1 g
  · intro c w u g hc ho
    refine ⟨ho.1, ?_⟩
    have ht : unpack (g.program c w).2.lookup sid = unpack g.lookup sid := by
      unfold unpack
      congr 1 <;> funext x <;> exact lookup_outside sid c hc w g _
    exact ht.trans ho.2

set_option maxHeartbeats 1600000 in
open AuthenticatedAbsorb in
theorem ideal_run_eq_of_kernels (sid : Sid) (encS : ProbComp P.EncCoins)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthenticatedReceiver.Caller P sid AQ AR LA) (k : ℕ) (z : List Bool)
    (classicalStep : ClassicalLaw (W := (joint A {1} Z).Reg k) (Ref := Unit)
      (AuthenticatedIdealPrefix.core sid encS k) repr (kernel sid encS) (ok sid))
    (keep : ∀ j st r st', ok sid st → (r,st') ∈ (kernel sid encS j st).support → ok sid st')
    (K : ClassicalCoupling sid (idealBank sid) (liftStep (idealStep sid encS)) (kernel sid encS)
      (fun s t => s = t ∧ ReceiverIdealSteps.valid s.1)) :
    Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
      (AuthenticatedReceiver.simulator sid encS A) {1} Z k z =
      ReceiverRuntime.execution sid encS (environment sid {1} A Z) k z := by
  rw [show AuthenticatedReceiver.simulator sid encS A =
      compSim A (AuthenticatedReceiver.core sid encS) from rfl,
    AuthenticatedAbsorb.exec_compSim A (AuthenticatedReceiver.core sid encS)]
  unfold Quantum.GlobalPort.exec qgExec
  rw [bindEnv_scopedJoint A {1} Z k z]
  change (AuthenticatedIdealPrefix.core sid encS k).run (joint A {1} Z k z)
    ((joint A {1} Z).init k z) = _
  have hn := closed_native_run_scoped (L := LocalL P k) (R := LocalR P)
    (W := (joint A {1} Z).Reg k) (Ref := Unit) (t := sid) (C := {1})
    (AuthenticatedIdealPrefix.core sid encS k) AuthNativeReceiver.repr (setup sid encS k)
    (kernel sid encS) classicalStep keep (initial encS) (initial_eq sid encS k) (initial_ok sid encS)
    (joint A {1} Z k z) (joint_permitted sid {1} A Z k z) ((joint A {1} Z).init k z)
  refine hn.trans ?_
  rw [ideal_execution_eq]
  simp only [initial, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  apply congrArg (PMF.bind _)
  funext T
  apply congrArg (PMF.bind _)
  funext m
  have hb : agrees sid [] (idealBank sid (oldStart T m)) (startBank T) := by
    rw [oldBank_start]
    exact agrees_empty _ _
  exact (environment_run sid {1} A Z k z K (oldStart T m) (oldStart T m)
      (startBank T) ⟨rfl,valid_start T m⟩ hb).symm
/-- The absorbed authenticated ideal execution equals the genuine legacy
receiver simulator against the same compiled public caller. -/
theorem ideal_run_eq (sid : Sid) (encS : ProbComp P.EncCoins)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthenticatedReceiver.Caller P sid AQ AR LA) (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (nativeSetup P Sid) (AuthenticatedForward.protocol sid)
      (AuthenticatedReceiver.simulator sid encS A) {1} Z k z =
      ReceiverRuntime.execution sid encS (environment sid {1} A Z) k z :=
  ideal_run_eq_of_kernels sid encS A Z k z (AuthNativeReceiver.law sid encS k)
    (AuthNativeReceiver.keep sid encS) (AuthNativeReceiver.coupling sid encS)
end QromOT.BatchOT.Global.AuthReceiverIdealEnd
