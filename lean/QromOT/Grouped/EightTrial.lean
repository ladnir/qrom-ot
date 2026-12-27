import QromOT.Grouped.EightWriteLoss

/-! # The real and ideal laws at first verification -/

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


theorem move_four {A B C D F R : Type} (p : PMF A) (q : PMF B) (r : PMF C)
    (s : PMF D) (t : PMF F) (f : A → B → C → D → F → PMF R) :
    (p.bind fun a => q.bind fun b => r.bind fun c => s.bind fun d => t.bind fun e =>
      f a b c d e) =
    (q.bind fun b => r.bind fun c => s.bind fun d => t.bind fun e => p.bind fun a =>
      f a b c d e) := by
  rw [bind_comm_two]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => bind_comm_two ..))


variable (B : Base S Sid)
def ambient : State Sid S.Value := fresh sid B (fun a => B (sid,a))

def tape (b : Branches S) (u : Correction S.n) : SenderGame.Tape S :=
  ⟨Function.uncurry K,k,z,b,u⟩

def actualRules : PMF (Rule S) :=
  (𝒰 (Branches S)).bind fun b => (𝒰 (Bits S.n)).map fun u =>
    realRule T k (tape k z K b (u,0)).r

def idealRules : PMF (Rule S) :=
  (𝒰 (Branches S)).bind fun b => (𝒰 (Correction S.n)).map fun u =>
    idealRule T (tape k z K b u)

def prior :=
  let U := patched T k z K
  (actualRules U k z K).bind (game sid U k E Y ρ (ambient sid B))

def postCheck (delayed : Bool) :=
  let U := patched T k z K
  (idealRules U k z K).bind (once E sid Y ρ T k z K (ambient sid B) delayed)

variable (enc : ProbComp Coins) (key : ProbComp S.SK)

theorem draw_real (ok : E.allowed sid {0} Y) :
    ((𝒰 (Branches S)).bind fun b => (remaining enc S).eval.bind fun t =>
      let w := (B,b,t)
      let r := template key w
      let U := patched T k z K
      adversarial E sid Y ρ w U k (restored (SenderGame.branch K r b) k z)) =
      prior E sid Y ρ T k z K B := by
  unfold prior actualRules
  rw [PMF.bind_bind]
  refine congrArg _ (funext fun b => ?_)
  let V := fun a : S.Address => B (sid,a)
  have rwRun (t : Rest S) :=
    continue_real sid T k (template key (B,b,t)) t.2 E Y ρ ok B V add_self_eq_zero_of_zmod2 z K
  let run := fun u : Bits S.n => game sid (patched T k z K) k E Y ρ (ambient sid B)
    (realRule (patched T k z K) k (tape k z K b (u,0)).r)
  have eq (t : Rest S) : adversarial E sid Y ρ (B,b,t) (patched T k z K) k
      (restored (SenderGame.branch K (template key (B,b,t)) b) k z) = run t.1 := rwRun t
  rw [PMF.bind_map]
  simp only [eq,remaining,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,
    PMF.bind_bind,PMF.pure_bind,PMF.bind_const]
  rfl

variable [Fintype Sid]

def trial (h : Base S Sid → S.Book → Secrets S → S.KeysMsg → S.Masks → PMF Bool) :=
  (𝒰 (Base S Sid)).bind fun b => (𝒰 S.Book).bind fun t =>
    (samplePi (ι := S.CellIndex) key).eval.bind fun y =>
      (𝒰 S.KeysMsg).bind fun a => (𝒰 S.Masks).bind fun m => h b t (Function.curry y) a m

def priorTrial := trial key (fun b t c a m => prior E sid Y ρ t a m c b)
def postTrial (delayed : Bool) :=
  trial key (fun b t c a m => postCheck E sid Y ρ t a m c b delayed)

theorem real_trial (ok : E.allowed sid {0} Y) :
    expanded enc key (adversarial E sid Y ρ) = priorTrial E sid Y ρ key := by
  simp only [expanded,side,Switch.full,PMF.bind_bind,PMF.bind_map,Function.comp_def,priorTrial,trial]
  refine congrArg _ (funext fun b => ?_)
  conv_lhs => arg 2; ext a; rw [move_four]
  rw [move_four]
  refine congrArg _ (funext fun t => congrArg _ (funext fun y =>
    congrArg _ (funext fun a => congrArg _ (funext fun m => ?_))))
  exact draw_real E sid Y ρ t a m (Function.curry y) b enc key ok

end Checkpoint
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
