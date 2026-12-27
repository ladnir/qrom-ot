import QromOT.Grouped.EightKeyEnds

/-! # The common coins and key tests in both authenticated executions -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.KeyGame
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000


open QromOT.BatchOTq
variable {S : Suite} {Sid W Ref : Type} [Fintype Sid] [DecidableEq Sid]
    (E : S.Encoding Sid) (sid : Sid) (enc : ProbComp Coins) (key : ProbComp S.SK)

abbrev Rest (S : Suite) := Bits S.n × S.TapeS

def remaining (S : Suite) : ProbComp (Rest S) := do
  let b ← ProbComp.uniform (Bits S.n)
  let ξ ← ProbComp.uniform Nonce
  let η ← ProbComp.uniform Salt
  let c ← samplePi (ι := S.G) enc
  have : Nonempty {d : Seed // S.π d = 1} := ⟨S.one,S.odd⟩
  let d ← ProbComp.uniform {d : Seed // S.π d = 1}
  let ζ ← ProbComp.uniform Salt
  return (b,⟨ξ,η,c,d.val,ζ⟩)

abbrev Side (S : Suite) (Sid : Type) := Base S Sid × (S.G → Digit) × Rest S

def side (S : Suite) (Sid : Type) [Fintype Sid] [DecidableEq Sid] : PMF (Side S Sid) :=
  (𝒰 (Base S Sid)).bind fun B => (𝒰 (S.G → Digit)).bind fun b =>
    (remaining enc S).eval.map fun t => (B,b,t)

def template (w : Side S Sid) : S.TapeR :=
  ⟨fun _ => key.eval.support_nonempty.some,w.2.1,0,0,w.2.2.1⟩

abbrev Run (S : Suite) (Sid : Type) :=
  Side S Sid → S.Book → S.KeysMsg → S.TapeR → PMF Bool

def context (run : Run S Sid) : Switch.View S :=
  Switch.mix (side enc S Sid) fun w => Switch.initial (template key w) 0 (run w)

def actual (run : Run S Sid) :=
  (side enc S Sid).bind fun w => Switch.original key (template key w) (run w)

variable (f : Honest.Draw S Sid → PMF Bool)

omit [Fintype Sid] [DecidableEq Sid] in
theorem tape_split (g : GlobalState S Sid) :
    ((initial enc key).eval.bind fun m => f (m,g)) =
    ((samplePi (ι := S.G) key).eval.bind fun secrets => (𝒰 (S.G → Digit)).bind fun b =>
      (𝒰 (S.G → Pad)).bind fun z => (𝒰 (S.G → Pad)).bind fun l =>
      (remaining enc S).eval.bind fun t =>
        f ({r := ⟨secrets,b,z,l,t.1⟩,s := t.2},g)) := by
  simp only [initial,remaining,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,
    PMF.bind_bind,PMF.pure_bind]

private theorem rearrange {A B C D F : Type} (p : PMF A) (q : PMF B)
    (u : PMF C) (v : PMF D) (w : PMF F) (g : A → B → C → D → D → F → PMF Bool) :
    (p.bind fun T => q.bind fun y => u.bind fun b => v.bind fun z => v.bind fun l =>
      w.bind fun t => g T y b z l t) =
    (u.bind fun b => w.bind fun t => q.bind fun y => p.bind fun T => v.bind fun z =>
      v.bind fun l => g T y b z l t) := by
  rw [PMF.bind_comm]
  conv => lhs; arg 2; ext y; rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun b => ?_)
  conv => rhs; rw [PMF.bind_comm]
  refine congrArg _ (funext fun y => ?_)
  conv => rhs; rw [PMF.bind_comm]
  refine congrArg _ (funext fun T => ?_)
  conv => rhs; rw [bind_comm_two]

theorem tapes_eq :
    (Honest.tapes E enc key).bind f =
      actual enc key (fun w T _ r => f ({r,s := w.2.2.2},fresh sid w.1 T)) := by
  unfold Honest.tapes
  rw [PMF.bind_bind,setup_law sid E]
  simp only [actual,side,PMF.bind_bind,PMF.bind_map,Function.comp_def,tape_split enc key f,Switch.original,template]
  refine congrArg (PMF.bind (𝒰 (Base S Sid))) (funext fun B => ?_)
  exact rearrange (𝒰 S.Book) (samplePi (ι := S.G) key).eval (𝒰 (S.G → Digit))
    (𝒰 (S.G → Pad)) (remaining enc S).eval
    (fun T y b z l t => f ({r := ⟨y,b,z,l,t.1⟩,s := t.2},fresh sid B T))

variable [Fintype S.SK]

theorem context_law (run : Run S Sid) :
    Switch.hybrid key (context enc key run) {0} = actual enc key run := by
  simp only [context,Switch.hybrid_mix,actual,Switch.initial_law key _ _ _
    add_self_eq_zero_of_zmod2]

def expanded (run : Run S Sid) :=
  (side enc S Sid).bind fun w => Switch.full key (template key w) (run w)

def senderFee (run : Run S Sid) :=
  Switch.chain key (context enc key run) {0} (univ.erase 0).toList

theorem sender_change (run : Run S Sid) :
    |(actual enc key run true).toReal - (expanded enc key run true).toReal| ≤
      senderFee enc key run := by
  rw [abs_sub_comm,← context_law]
  have h := Switch.sender key (context enc key run) 0 (fun _ hj =>
    Switch.blind_mix _ _ fun w => Switch.blind_other (template key w) 0 (run w) hj)
  unfold Switch.gap at h
  conv at h => lhs; arg 1; lhs; simp only [context,Switch.hybrid_mix,Switch.all_law]
  exact h

abbrev Passive (S : Suite) (Sid : Type) :=
  Side S Sid → S.Book → S.KeysMsg → PMF Bool

def visible (run : Passive S Sid) : Run S Sid := fun w T k _ => run w T k

def unkeyed (run : Passive S Sid) := (side enc S Sid).bind fun w => Switch.uniform (run w)

def passiveFee (run : Passive S Sid) :=
  Switch.advantage key (Switch.test key (context enc key (visible run)) ∅ 0)

theorem honest_change (run : Passive S Sid) :
    |(actual enc key (visible run) true).toReal - (unkeyed enc run true).toReal| =
      passiveFee enc key run := by
  rw [← context_law]
  have h := Switch.honest_switch key (context enc key (visible run)) 0
    (Switch.blind_mix _ _ fun _ _ _ _ _ => rfl)
  have hu : Switch.hybrid key (context enc key (visible run)) ∅ = unkeyed enc run := by
    unfold context unkeyed visible
    rw [Switch.hybrid_mix]
    exact congrArg _ (funext fun w => Switch.none_law key (template key w) 0 (run w))
  rw [Switch.gap,hu] at h
  exact h

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.KeyGame
