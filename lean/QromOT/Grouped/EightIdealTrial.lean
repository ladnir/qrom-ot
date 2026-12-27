import QromOT.Grouped.EightTrial

/-! # Charging the actual ideal controller’s write once -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000
variable {S : Suite}

namespace Checkpoint
open Finset Cslib.Probability.PMF KeyGame SenderGame
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  (E : S.Encoding Sid) (sid : Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
  (T : S.Book) (k : S.KeysMsg) (z : S.Masks) (K : SenderGame.Secrets S)
  (g : GlobalState S Sid)



variable [Fintype Sid] (key : ProbComp S.SK) {AQ AR : Type} {LA : ℕ → AQ → Type}

def simulator (A : E.RealAdv sid AQ AR LA) : E.IdealAdv sid AQ AR LA :=
  Global.AuthenticatedAbsorb.compSim A (E.server sid (SenderGame.init key) SenderGame.step)

theorem ideal_trial (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {0} AQ AR LA)
    (j : ℕ) (v : List Bool) :
    let J := joint A {0} Z
    Quantum.GlobalPort.exec E.setup (E.ideal sid) (simulator E sid key A) {0} Z j v =
      postTrial E sid (J j v) (J.init j v) key true := by
  unfold simulator
  dsimp only
  rw [ideal_exec]
  unfold play postTrial trial
  rw [PMF.bind_bind,setup_law sid E]
  refine congrArg _ (funext fun b => congrArg _ (funext fun t => ?_))
  simp only [SenderGame.init,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,
    PMF.bind_map,PMF.bind_bind,PMF.pure_bind,Function.comp_def,postCheck,idealRules]
  refine congrArg _ (funext fun y => congrArg _ (funext fun a =>
    congrArg _ (funext fun m => congrArg _ (funext fun d => congrArg _ (funext fun u => ?_)))))
  exact continue_ideal sid t _ ⟨y,a,m,d,u⟩ E _ _ (joint_allowed E sid {0} A Z j v)
    b (fun x => b (sid,x)) rfl

omit [Fintype Sid] in
theorem draw_last (B : Base S Sid) (delayed : Bool) :
    ((𝒰 S.KeysMsg).bind fun a => (𝒰 S.Masks).bind fun m =>
      postCheck E sid Y ρ T a m K B delayed) =
    ((𝒰 (Branches S)).bind fun b => (𝒰 (Correction S.n)).bind fun u =>
      drawn E sid Y ρ T K (ambient sid B)
        (fun a m => idealRule (patched T a m K) (tape a m K b u)) delayed) := by
  simp only [postCheck,idealRules,PMF.bind_bind,PMF.bind_map,drawn,Function.comp_def]
  rw [← bind_comm_two (𝒰 (Branches S))]
  exact congrArg _ (funext fun _ => (bind_comm_two ..).symm)

theorem trial_write [Fintype S.SK] {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) :
    |(postTrial E sid Y ρ key false true).toReal -
      (postTrial E sid Y ρ key true true).toReal| ≤
      Q * 2 / √(Fintype.card Pad) := by
  unfold postTrial trial
  refine common _ fun B => common _ fun U => common _ fun y => ?_
  rw [draw_last,draw_last]
  exact common _ fun b => common _ fun u => write_loss E sid Y ρ U (Function.curry y)
    (ambient sid B) (fun a m => idealRule (patched U a m (Function.curry y))
      (tape a m (Function.curry y) b u)) hq

end Checkpoint
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
