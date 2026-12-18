import QromOT.Grouped.IdealRun
import QromOT.Grouped.Both

/-! # Native executions as two games with the same adaptive quantum caller -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held State)
open QromOT.BatchOTq QromOT.BatchOT.Global.AuthenticatedAbsorb
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1200000

variable {P : Params} {S : Shape P} {Sid AQ AR : Type} {LA : ℕ → AQ → Type}
  [LocalCodec S.codec] [Nonempty S.codec.Random] [Nonempty P.OutSeed] [Nonempty S.D]
  [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  [Fintype Sid] [DecidableEq Sid] [∀ x, Nonempty (S.Value x)]
  (E : S.Encoding Sid) (sid : Sid) (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)
  (A : E.RealAdv sid AQ AR LA) (C : Finset (Fin 2)) (Z : E.Caller sid C AQ AR LA)
  (k : ℕ) (z : List Bool)

def draw (S : Shape P) [Nonempty S.codec.Random] : ProbComp S.Memory := do
  let r ← S.receiverCoins key
  let s ← S.senderCoins enc
  return {r,s}

variable {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

def realGame (Y : E.CallerProgram W Bool) (ρ : Device W Ref) :=
  E.play (plainReal sid C S) ((E.setup 0).init.eval.bind fun g =>
    (draw enc key S).eval.map (·,g)) Y ρ

def idealGame (Y : E.CallerProgram W Bool) (ρ : Device W Ref) :=
  if C = ∅ then
    E.play (plainIdeal sid C (Sim.honest (S := S))) ((E.setup 0).init.eval.bind fun g =>
      (draw enc key S).eval.map fun m => (m,{},g)) Y ρ
  else
    E.play (plainIdeal sid C (Sim.single (S := S) C)) ((E.setup 0).init.eval.bind fun g =>
      (Sim.init enc key S).eval.map fun m => (m,{},g)) Y ρ

omit [Nonempty S.D] in
theorem real_exact :
    Quantum.GlobalPort.exec E.setup (E.real sid enc key) A C Z k z =
      E.realGame sid enc key C (joint A C Z k z) ((joint A C Z).init k z) := by
  rw [exec_eq E.setup]
  refine Eq.trans (real_run E sid C k enc key _ _) ?_
  unfold backend realGame
  rw [QMachine.comp_init_eval]
  rfl

omit [LocalCodec S.codec] [Nonempty S.codec.Random] [Nonempty P.OutSeed] [Nonempty S.D]
  [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem ideal_init {M : Type} (init : ProbComp M)
    (step : S.Schedule → M → Sim.Code S (Option S.Message × M)) :
    (E.idealBackend sid C k init step).init.eval = (E.setup 0).init.eval.bind fun g =>
      init.eval.map fun m => (m,({} : BatchState P),g) := by
  unfold idealBackend
  rw [QMachine.comp_init_eval]
  change (((front (E.ideal sid) C k).comp (E.setup k)).init.eval.bind fun w =>
    init.eval.map (·,w)) = _
  rw [QMachine.comp_init_eval,PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun g => ?_)
  change (((pure ({} : BatchState P) : ProbComp _).eval.map (·,g)).bind fun w =>
    init.eval.map (·,w)) = _
  rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]

theorem ideal_exact (hc : C ≠ Finset.univ) :
    Quantum.GlobalPort.exec E.setup (E.ideal sid) (E.simulator sid enc key A) C Z k z =
      E.idealGame sid enc key C (joint A C Z k z) ((joint A C Z).init k z) := by
  unfold simulator
  rw [Global.AuthenticatedAbsorb.exec_compSim]
  change (((outer (E.controller sid enc key) C k).comp (front (E.ideal sid) C k)).comp
    (E.setup k)).run (Quantum.GlobalPort.bindEnv (outside (held sid 2) Position.party C)
      (scopedJoint A C Z) k z) ((joint A C Z).init k z) = _
  rw [bindEnv_scopedJoint A C Z k z]
  unfold idealGame
  rcases splitC C with rfl|rfl|rfl|rfl
  · rw [ite_eq_left rfl]
    refine Eq.trans (ideal_unplaced E sid ∅ k (draw enc key S) Sim.honest _ _) ?_
    rw [ideal_init]
    rfl
  · rw [ite_eq_right (by decide : ({0} : Finset (Fin 2)) ≠ ∅)]
    refine Eq.trans (ideal_unplaced E sid {0} k (Sim.init enc key S) (Sim.single {0}) _ _) ?_
    rw [ideal_init]
    rfl
  · rw [ite_eq_right (by decide : ({1} : Finset (Fin 2)) ≠ ∅)]
    refine Eq.trans (ideal_unplaced E sid {1} k (Sim.init enc key S) (Sim.single {1}) _ _) ?_
    rw [ideal_init]
    rfl
  · contradiction

end QromOT.BatchOT.Grouped.Shape.Encoding
