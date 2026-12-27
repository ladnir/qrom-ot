import QromOT.Grouped.EightTranscriptIdeal
import QromOT.Grouped.EightDeliveryBound

/-! # Initialized real and ideal games for a corrupt receiver

Both games use the same authenticated caller, including its initial advice.
Only the packet strategy and the table visible after the response change.
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

private theorem supported {X : Type} (μ : PMF X) (f g : X → PMF Bool)
    (h : ∀ x ∈ μ.support, f x = g x) : μ.bind f = μ.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ μ.support
  · rw [h x hx]
  · have hz : μ x = 0 := not_ne_iff.mp hx
    simp [hz]

variable {S : Suite} {Sid W Ref : Type} (E : S.Encoding Sid) (sid : Sid)
  [Fintype Sid] [DecidableEq Sid] (enc : ProbComp Coins) (key : ProbComp S.SK)
  [Wires W] [Fintype Ref] [DecidableEq Ref] (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

def runReal (w : Honest.Draw S Sid) : PMF Bool :=
  let T := localTable sid w.2
  closed (E.compile sid (fun _ => T) (action (actual T w.1.s)) Y {} w.2) ρ

def runIdeal (g : State Sid S.Value) (t : Split.Local S) : PMF Bool :=
  let T := localTable sid g
  closed (E.compile sid (visible T t) (action (strategy T t)) Y {} g) ρ

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

def simulator (A : E.RealAdv sid AQ AR LA) : E.IdealAdv sid AQ AR LA :=
  Global.AuthenticatedAbsorb.compSim A (E.server sid (Split.init enc) Split.step)

theorem real_game (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {1} AQ AR LA)
    (k : ℕ) (z : List Bool) :
    let J := joint A {1} Z
    Quantum.GlobalPort.exec E.setup (E.real sid enc key) A {1} Z k z =
      (Honest.tapes E enc key).bind (runReal E sid (J k z) (J.init k z)) := by
  dsimp only
  rw [real_exec]
  unfold backend
  rw [QMachine.comp_init_eval]
  refine supported (Honest.tapes E enc key) _ _ ?_
  rintro ⟨m,g⟩ hw
  unfold Honest.tapes at hw
  rw [PMF.mem_support_bind_iff] at hw
  obtain ⟨g',_,hw⟩ := hw
  obtain ⟨u,hu,h⟩ := (PMF.mem_support_map_iff ..).mp hw
  have e : u = m := (Prod.mk.inj h).1
  subst u
  obtain ⟨hm,_⟩ := Honest.initial_support enc key m hu
  exact (implements_real (localTable sid g) m.s m.r sid).law E _
    (joint_allowed E sid {1} A Z k z) {} (m,g) ⟨hm,rfl⟩ g (ForeignEq.refl _ _) _

theorem fresh (t : Split.Local S) (ht : t ∈ (Split.init enc).eval.support) :
    t = {t with phase := .start,inbox := none,outbox := none} := by
  simp only [Split.init,ProbComp.eval_bind,ProbComp.eval_pure,PMF.mem_support_bind_iff,
    PMF.support_pure,Set.mem_singleton_iff] at ht
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := ht
  rfl

theorem ideal_game (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {1} AQ AR LA)
    (k : ℕ) (z : List Bool) :
    let J := joint A {1} Z
    Quantum.GlobalPort.exec E.setup (E.ideal sid) (simulator E sid enc A) {1} Z k z =
      (E.setup 0).init.eval.bind fun g =>
        (Split.init enc).eval.bind (runIdeal E sid (J k z) (J.init k z) g) := by
  dsimp only
  unfold simulator
  rw [ideal_exec]
  unfold play
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun g => ?_)
  rw [PMF.bind_map]
  refine supported _ _ _ ?_
  intro t ht
  have h := fresh enc t ht
  exact (implements_ideal (localTable sid g) t sid).law E _
    (joint_allowed E sid {1} A Z k z) {} (t,{},g)
    ⟨congrArg (fun a => (a,({} : IdealState S),g)) h,rfl⟩ g (ForeignEq.refl _ _) _

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript
