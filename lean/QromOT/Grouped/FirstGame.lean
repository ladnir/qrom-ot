import QromOT.Grouped.Globals
import QromOT.Grouped.AdaptiveSuffix

/-! # Instantiating the key tests on the live corrupt-sender game -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape
open Cslib Cslib.Quantum Cslib.Probability.PMF Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000

variable {P : Params} {S : Shape P}

instance : Fintype S.Sender :=
  Fintype.ofInjective (fun s : S.Sender =>
    (s.base,s.difference,s.salt,s.offsets,s.coins,s.randomness,s.finalSalt))
    (by rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ h; simp_all)

instance : Fintype S.Receiver :=
  Fintype.ofInjective (fun r : S.Receiver => (r.choice,r.key,r.z,r.l,r.matrix))
    (by rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ h; simp_all)

namespace Switch

/-- Draw the surrounding randomness inside the test. In particular an entire
foreign-session oracle table never becomes fixed nonuniform advice. -/
def mix {X : Type} (p : PMF X) (f : X → View S) : View S :=
  fun T K r => p.bind fun x => f x T K r

theorem hybrid_mix [Nonempty S.Table] (key : ProbComp P.KeyCoins) {X : Type}
    (p : PMF X) (f : X → View S) (A : Finset S.A) :
    hybrid key (mix p f) A = p.bind fun x => hybrid key (f x) A := by
  unfold hybrid mix
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg _ (funext fun T => ?_)
  conv_rhs => rw [PMF.bind_comm]
  refine congrArg _ (funext fun z => ?_)
  rw [PMF.bind_comm]

theorem blind_mix {X : Type} (p : PMF X) (f : X → View S) {a : S.A}
    (h : ∀ x, Blind (f x) a) : Blind (mix p f) a := by
  intro T K r t
  exact congrArg (PMF.bind p) (funext fun x => h x T K r t)

end Switch

namespace Encoding

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  (E : S.Encoding Sid) (sid : Sid) (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)
  (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

def continueReal (B : Base S Sid) (s : S.Sender) (T : S.Table) (_ : S.First)
    (r : S.Receiver) : PMF Bool :=
  E.play (plainReal sid {0} S) (PMF.pure ({r,s},fresh sid B T)) Y ρ

variable [Fintype Sid] [∀ x, Nonempty (S.Value x)] [Nonempty P.OutSeed]
  [Nonempty S.codec.Random] [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt]

def firstGame (f : S.Receiver → (S.Table → S.First → S.Receiver → PMF Bool) → PMF Bool) :=
  (𝒰 (Base S Sid)).bind fun B => (S.senderCoins enc).eval.bind fun s =>
    (S.receiverCoins key).eval.bind fun r => f r (E.continueReal sid Y ρ B s)

theorem original_game :
    E.realGame sid enc key {0} Y ρ =
    E.firstGame sid enc key Y ρ (Switch.original key) := by
  have : Nonempty S.A := ⟨S.bits.symm 0⟩
  unfold realGame play
  rw [PMF.bind_bind,setup_law sid E]
  unfold firstGame
  refine congrArg _ (funext fun B => ?_)
  simp only [draw,ProbComp.eval_bind,ProbComp.eval_pure,PMF.bind_map,
    PMF.bind_bind, PMF.pure_bind,Function.comp_def]
  conv =>
    lhs
    arg 2
    ext T
    rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun s => ?_)
  simp only [receiverCoins,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,
    PMF.bind_bind,PMF.pure_bind,Switch.original,PMF.bind_const,continueReal,play]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun b => ?_)
  rw [PMF.bind_comm]
  conv => rhs; rw [bind_comm_two]
  refine congrArg _ (funext fun y => congrArg _ (funext fun T => ?_))
  conv => rhs; rw [bind_comm_two]

theorem bind_gap {X : Type} [Fintype X] (p : PMF X) (f g : X → PMF Bool) (ε : X → ℝ)
    (h : ∀ x, |(f x true).toReal - (g x true).toReal| ≤ ε x) :
    |(p.bind f true).toReal - (p.bind g true).toReal| ≤ average p ε := by
  simp only [bind_apply_toReal, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

variable [Nonempty S.D] [Nonempty P.RowPub]

def senderView (a : S.A) : Switch.View S :=
  Switch.mix (𝒰 (Base S Sid)) fun B => Switch.mix (S.senderCoins enc).eval fun s =>
    Switch.mix (S.receiverCoins key).eval fun r =>
      Switch.initial r a (E.continueReal sid Y ρ B s)

def keyLoss (a : S.A) :=
  Switch.chain key (E.senderView sid enc key Y ρ a) {a} (Finset.univ.erase a).toList

theorem key_bound (a : S.A) (hp : ∀ z : P.Pad, z + z = 0) :
    |(E.realGame sid enc key {0} Y ρ true).toReal -
      (E.firstGame sid enc key Y ρ (fun r => Switch.full key r) true).toReal| ≤
      E.keyLoss sid enc key Y ρ a := by
  rw [original_game,abs_sub_comm]
  have h := Switch.sender key (E.senderView sid enc key Y ρ a) a (by
    intro j hj
    exact Switch.blind_mix _ _ fun B => Switch.blind_mix _ _ fun s =>
      Switch.blind_mix _ _ fun r => Switch.blind_other r a _ hj)
  unfold Switch.gap at h
  simpa only [keyLoss,senderView,Switch.hybrid_mix,Switch.all_law,
    Switch.initial_law key _ _ _ hp,firstGame] using h

theorem key_native {AQ AR : Type} {LA : ℕ → AQ → Type}
    (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {0} AQ AR LA) (k : ℕ) (z : List Bool)
    (a : S.A) (hp : ∀ v : P.Pad, v + v = 0) [LocalCodec S.codec] :
    let ctx := Global.AuthenticatedAbsorb.joint A {0} Z
    |(Cslib.Crypto.Protocols.UC.Quantum.GlobalPort.exec E.setup (E.real sid enc key) A {0} Z k z true).toReal -
      (E.firstGame sid enc key (ctx k z) (ctx.init k z) (fun r => Switch.full key r) true).toReal| ≤
      E.keyLoss sid enc key (ctx k z) (ctx.init k z) a := by
  dsimp only
  rw [real_exact]
  exact key_bound E sid enc key _ _ a hp

end Encoding
end QromOT.BatchOT.Grouped.Shape
