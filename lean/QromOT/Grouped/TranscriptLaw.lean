import QromOT.Grouped.TranscriptIdeal
import QromOT.Grouped.Trial

/-! # Both native receiver games with arbitrary scheduling and advice -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
open Checkpoint (ambient)
open Cslib.Probability.PMF
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable (T : S.Table) (t : Sim.Tape S) {Sid W Ref : Type} [DecidableEq Sid] (sid : Sid)
  [LocalCodec S.codec]

def states (x : Log S) (g : State Sid S.Value) := (toIdeal T t x,toOT t x,g)

theorem implements_ideal :
    Implements sid {1} (plainIdeal sid {1} (Sim.single {1})) (visible T t)
      (action (strategy T t))
      (fun x m => m = states T t x m.2.2 ∧ localTable sid m.2.2 = visible T t x) := by
  constructor
  · exact fun _ _ h => h.2
  · rintro i x ⟨m,b,g⟩ ⟨h,hg⟩
    rw [h]
    rcases i with ⟨j,u⟩|⟨_,_⟩|q
    · let y := action (strategy T t) (.inl (j,u)) x
      refine ⟨states T t y.2 g,?_,⟨rfl,?_⟩,ForeignEq.refl _ _⟩ <;>
        rcases x with ⟨a,v⟩ <;> cases a with
        | initial p => cases p <;> fin_cases j <;> cases u <;> first | rfl | exact hg
        | replied k p => cases p <;> fin_cases j <;> cases u <;> first | rfl | exact hg
        | finished => fin_cases j <;> cases u <;> first | rfl | exact hg
    · exact ⟨_,rfl,⟨rfl,hg⟩,ForeignEq.refl _ _⟩
    · obtain ⟨g',ha,hb,hc⟩ := net_ideal T t sid g x q hg
      refine ⟨states T t (network (strategy T t) q x).2 g',?_,⟨rfl,hb⟩,hc⟩
      dsimp only [plainIdeal,states,action]
      unfold Sim.Executes at ha
      rw [ha,PMF.pure_map]
  · rintro c w x ⟨m,b,g⟩ ⟨h,hg⟩ hc
    rw [h]
    exact ⟨⟨rfl,(preserved sid {1} g c hc w).trans hg⟩,rfl⟩

variable [Wires W] [Fintype Ref] [DecidableEq Ref] (E : S.Encoding Sid)
  (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (ok : E.allowed sid {1} Y)

include ok in
theorem ideal_law (B : Base S Sid) :
    E.play (plainIdeal sid {1} (Sim.single {1})) (PMF.pure (⟨t,.start,none,none⟩,{},fresh sid B T)) Y ρ =
      closed (E.compile sid (visible T t) (action (strategy T t)) Y {} (ambient sid B)) ρ := by
  unfold play
  rw [PMF.pure_bind]
  exact (implements_ideal T t sid).law E Y ok {} _ ⟨rfl,local_fresh _ _ _⟩ _
    (foreign_fresh _ _ _ _) ρ

variable [Fintype Sid] [∀ x, Nonempty (S.Value x)] [Nonempty P.OutSeed]
    [Nonempty S.codec.Random] [Nonempty S.D]
    [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)

def play (g : GlobalState S Sid) (v : Log S → S.Table) (f : Strategy S) :=
  closed (E.compile sid v (action f) Y {} g) ρ

def realCase (g : GlobalState S Sid) (s : S.Sender) :=
  play sid E Y ρ g (fun _ => T) (actual T s)

def idealCase (g : GlobalState S Sid) (s : S.Sender) :=
  (𝒰 (BitVec P.wb)).bind fun h => (𝒰 (P.Check → ZMod 2)).bind fun tags =>
    (𝒰 (Fin P.n → P.M)).bind fun pads =>
      play sid E Y ρ g (switch T (bound T s h)) (masked T s h tags pads)

def globalCase (stage : S.Table → GlobalState S Sid → S.Sender → PMF Bool) :=
  (𝒰 (Base S Sid)).bind fun b => (𝒰 S.Table).bind fun U =>
    (S.senderCoins enc).eval.bind (stage U (ambient sid b))

omit [LocalCodec S.codec] [Nonempty S.D] in
include ok in
theorem real_global :
    E.realGame sid enc key {1} Y ρ =
      globalCase sid enc (fun U => realCase U sid E Y ρ) := by
  unfold realGame Encoding.play globalCase
  rw [PMF.bind_bind,setup_law sid E]
  refine congrArg _ (funext fun b => congrArg _ (funext fun U => ?_))
  simp only [draw,ProbComp.eval_bind,ProbComp.eval_pure,PMF.bind_map,PMF.bind_bind,
    PMF.pure_bind,Function.comp_def]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun s => ?_)
  refine Eq.trans ?_ (PMF.bind_const (S.receiverCoins key).eval _)
  refine congrArg _ (funext fun r => ?_)
  have h := real_law U s r sid E Y ρ ok b (fun a => b (sid,a))
  unfold Encoding.play at h
  rw [PMF.pure_bind] at h
  exact h

include ok in
theorem ideal_global :
    E.idealGame sid enc key {1} Y ρ =
      globalCase sid enc (fun U => idealCase U sid E Y ρ) := by
  unfold idealGame
  rw [ite_eq_right (by decide)]
  unfold Encoding.play globalCase
  rw [PMF.bind_bind,setup_law sid E]
  refine congrArg _ (funext fun b => congrArg _ (funext fun U => ?_))
  simp only [Sim.init,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,
    PMF.bind_map,PMF.bind_bind,PMF.pure_bind,Function.comp_def]
  have hi (t : Sim.Tape S) := ideal_law U t sid E Y ρ ok b
  simp only [Encoding.play,PMF.pure_bind] at hi
  simp only [hi,visible,strategy,PMF.bind_const]
  rfl

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
