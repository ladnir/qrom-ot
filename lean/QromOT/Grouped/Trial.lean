import QromOT.Grouped.WriteLoss

/-! # Laws of the independent tapes in the corrupt-sender comparison -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Checkpoint
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  (E : S.Encoding Sid) (sid : Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
  (T : S.Table) (k : S.First) (z : S.Masks) (K : S.G → S.A → P.KeyCoins)
  (g : GlobalState S Sid)


theorem move_four {A B C D F R : Type} (p : PMF A) (q : PMF B) (r : PMF C)
    (s : PMF D) (t : PMF F) (f : A → B → C → D → F → PMF R) :
    (p.bind fun a => q.bind fun b => r.bind fun c => s.bind fun d => t.bind fun e =>
      f a b c d e) =
    (q.bind fun b => r.bind fun c => s.bind fun d => t.bind fun e => p.bind fun a =>
      f a b c d e) := by
  rw [bind_comm_two]
  exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => bind_comm_two ..))

variable (r : S.Receiver) (B : Base S Sid)

def ambient : State Sid S.Value := fresh sid B (fun a => B (sid,a))

variable [Fintype Sid] [∀ x, Nonempty (S.Value x)] [Nonempty P.OutSeed]
    [Nonempty S.codec.Random] [Nonempty S.D] [Nonempty (S.G → S.A)]
    [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)

def trial (h : Base S Sid → S.Table → (S.G → S.A → P.KeyCoins) → S.First → S.Masks → PMF Bool) :=
  (𝒰 (Base S Sid)).bind fun b => (𝒰 S.Table).bind fun t =>
    (samplePi (ι := S.Index) key).eval.bind fun y =>
      (𝒰 S.First).bind fun a => (𝒰 S.Masks).bind fun m => h b t (Function.curry y) a m

def early (delayed : Bool) :=
  let U := patched T k z K
  (idealRules U k K r).bind (once E sid Y ρ T k z K (ambient sid B) delayed)

def before :=
  keyStage E sid T k z K Y (ambient sid B) ρ (fun U => actualRules U k K r)

omit [Fintype Sid] [∀ x, Nonempty (S.Value x)] [Nonempty S.codec.Random] [Nonempty S.D]
    [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem real_draw (s : S.Sender) (hp : ∀ v : P.Pad, v + v = 0) (ok : E.allowed sid {0} Y) :
    ((S.receiverCoins key).eval.bind fun v => E.continueReal sid Y ρ B s (patched T k z K) k
      (restored (branch K v v.choice) k z)) =
      before E sid Y ρ T k z K r B := by
  have ha : Nonempty S.A := ⟨S.bits.symm 0⟩
  simp only [continue_real sid T k _ _ E Y ρ ok B (fun a => B (sid,a)) hp z K]
  simp only [receiverCoins,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,
    PMF.bind_bind,PMF.pure_bind,before,keyStage,actualRules,PMF.bind_map]
  refine congrArg _ (funext fun b => ?_)
  let U := patched T k z K
  let run := fun u => game sid U k E Y ρ (ambient sid B)
    (realRule U k (branch K {r with matrix := u} b))
  change ((samplePi (ι := S.G) key).eval.bind fun _ =>
    (𝒰 (S.G → P.Pad)).bind fun _ => (𝒰 (S.G → P.Pad)).bind fun _ =>
      (𝒰 P.OutSeed).bind run) = (𝒰 P.OutSeed).bind run
  simp only [PMF.bind_const]

theorem real_trial (hp : ∀ v : P.Pad, v + v = 0) (ok : E.allowed sid {0} Y) :
    E.firstGame sid enc key Y ρ (fun v => Switch.full key v) =
      trial key (fun b t c a m => before E sid Y ρ t a m c r b) := by
  unfold firstGame trial Switch.full
  refine congrArg _ (funext fun b => ?_)
  refine Eq.trans ?_ (PMF.bind_const (S.senderCoins enc).eval _)
  refine congrArg _ (funext fun s => ?_)
  rw [move_four]
  refine congrArg _ (funext fun t => congrArg _ (funext fun y =>
    congrArg _ (funext fun a => congrArg _ (funext fun m => ?_))))
  exact real_draw E sid Y ρ t a m (Function.curry y) r b key s hp ok

end Checkpoint
end QromOT.BatchOT.Grouped.Shape.Encoding
