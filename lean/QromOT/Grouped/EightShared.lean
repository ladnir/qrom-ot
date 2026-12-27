import QromOT.Grouped.EightReceiverGames

/-! # A shared experiment for the two corrupt-receiver games

The comparison never needs an honest receiver's secret key. Both endpoints
draw the same encryption coins, salts, raw difference and dummy answers.
The real endpoint ignores the dummy answers; the ideal endpoint ignores
the raw difference. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000


variable {S : Suite} {Sid W Ref : Type} (E : S.Encoding Sid) (sid : Sid)
  [Fintype Sid] [DecidableEq Sid] (enc : ProbComp Coins) (key : ProbComp S.SK)
  [Wires W] [Fintype Ref] [DecidableEq Ref] (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

def shared : ProbComp (Split.Local S) := do
  let ξ ← ProbComp.uniform Nonce
  let η ← ProbComp.uniform Salt
  let coins ← QromOT.BatchOTq.samplePi (ι := S.G) enc
  have : Nonempty {d : Seed // S.π d = 1} := ⟨S.one,S.odd⟩
  let d ← ProbComp.uniform {d : Seed // S.π d = 1}
  let ζ ← ProbComp.uniform Salt
  let h ← ProbComp.uniform Digest
  let noise ← ProbComp.uniform (S.J → Bit)
  let pads ← ProbComp.uniform (Fin S.n → Msg)
  return {s := ⟨ξ,η,coins,d.val,ζ⟩,h,noise,pads}

abbrev Trial (S : Suite) := S.Book → Split.Local S → (Log S → S.Book) × Strategy S

def plain : Trial S := fun T t => (fun _ => T,actual T t.s)
def split : Trial S := fun T t => (visible T t,strategy T t)

def compare (trial : Trial S) : PMF Bool :=
  (E.setup 0).init.eval.bind fun g => (shared (S := S) enc).eval.bind fun t =>
    let f := trial (localTable sid g) t
    closed (E.compile sid f.1 (action f.2) Y {} g) ρ

theorem real_shared :
    (Honest.tapes E enc key).bind (runReal E sid Y ρ) = compare E sid enc Y ρ plain := by
  unfold Honest.tapes compare
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun g => ?_)
  simp only [initial,shared,ProbComp.eval_bind,ProbComp.eval_pure,PMF.bind_map,
    PMF.bind_bind,PMF.pure_bind,Function.comp_def,runReal,plain,PMF.bind_const]

private theorem ignoreDraw {X : Type} (μ : PMF X) (f : X → PMF Bool) (v : PMF Bool)
    (he : ∀ x, f x = v) : μ.bind f = v := by
  rw [show f = fun _ => v from funext he,PMF.bind_const]

theorem ideal_shared :
    ((E.setup 0).init.eval.bind fun g =>
      (Split.init enc).eval.bind (runIdeal E sid Y ρ g)) = compare E sid enc Y ρ split := by
  unfold compare
  refine congrArg (PMF.bind _) (funext fun g => ?_)
  simp only [Split.init,shared,ProbComp.eval_bind,ProbComp.eval_pure,PMF.bind_bind,
    PMF.pure_bind,runIdeal,split]
  refine congrArg (PMF.bind _) (funext fun ξ => congrArg (PMF.bind _) (funext fun η =>
    congrArg (PMF.bind _) (funext fun c => ?_)))
  symm
  apply ignoreDraw
  intro d
  rfl

variable {AQ AR : Type} {LA : ℕ → AQ → Type}

/-- Exact comparison, with the simulator fixed before the environment. -/
theorem receiver_reduction (A : E.RealAdv sid AQ AR LA) (Z : E.Caller sid {1} AQ AR LA)
    (k : ℕ) (z : List Bool) :
    let J := joint A {1} Z
    let game := compare E sid enc (J k z) (J.init k z)
    ((Quantum.GlobalPort.exec E.setup (E.real sid enc key) A {1} Z k z),
      (Quantum.GlobalPort.exec E.setup (E.ideal sid) (simulator E sid enc A) {1} Z k z)) =
      (game plain,game split) := by
  dsimp only
  rw [real_game,ideal_game,real_shared,ideal_shared]

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript
