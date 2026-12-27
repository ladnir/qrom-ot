import QromOT.Grouped.EightGlobals
import QromOT.Algebra.Average

/-! # Programming the first digest in the initialized receiver game

The comparison charges coherent queries by the joint adversary and environment.
The session is allowed to end before any request reaches the honest sender. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable {S : Suite} {Sid W Ref : Type} (E : S.Encoding Sid) (sid : Sid)
  [Fintype Sid] [DecidableEq Sid] (enc : ProbComp Coins) (key : ProbComp S.SK)
  [Wires W] [Fintype Ref] [DecidableEq Ref] (Y : E.CallerProgram W Bool) (ρ : Device W Ref)

/-- Only the digest changes. The encrypted masks and both output branches
still use the ordinary sender's difference. -/
def programmed : Trial S := fun T t =>
  let L := raw T t.s
  (switch T (installed T t.h L),normal T t.s t.h L)

def playAt (f : Trial S) (g : State Sid S.Value) (T : S.Book) (t : Split.Local S) :=
  closed (E.compile sid (f T t).1 (action (f T t).2) Y {} g) ρ

def rest : ProbComp S.TapeS := do
  let η ← ProbComp.uniform Salt
  let coins ← QromOT.BatchOTq.samplePi (ι := S.G) enc
  have : Nonempty {d : Seed // S.π d = 1} := ⟨S.one,S.odd⟩
  let d ← ProbComp.uniform {d : Seed // S.π d = 1}
  let ζ ← ProbComp.uniform Salt
  return ⟨0,η,coins,d.val,ζ⟩

def resample (s : S.TapeS) (h : Digest) (n : Nonce) : Split.Local S :=
  {s := {s with ξ := n},h,noise := 0,pads := 0}

theorem draw_order (f : Split.Local S → PMF Bool)
    (ignores : ∀ s h noise pads, f {s,h,noise,pads} = f {s,h,noise := 0,pads := 0}) :
    (shared enc).eval.bind f = (rest (S := S) enc).eval.bind fun s =>
      (𝒰 Digest).bind fun h => (𝒰 Nonce).bind fun n => f (resample s h n) := by
  rw [PMF.bind_comm (rest (S := S) enc).eval (𝒰 Digest)]
  conv => rhs; arg 2; ext h; rw [PMF.bind_comm]
  rw [PMF.bind_comm (𝒰 Digest) (𝒰 Nonce)]
  simp only [shared,rest,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,
    PMF.bind_bind,PMF.pure_bind,resample]
  apply congrArg (PMF.bind _)
  funext ξ
  rw [PMF.bind_comm (𝒰 Digest) (𝒰 Salt)]
  refine congrArg (PMF.bind _) (funext fun η => ?_)
  rw [PMF.bind_comm (𝒰 Digest) (QromOT.BatchOTq.samplePi (ι := S.G) enc).eval]
  refine congrArg (PMF.bind _) (funext fun coins => ?_)
  rw [PMF.bind_comm (𝒰 Digest)]
  refine congrArg (PMF.bind _) (funext fun d => ?_)
  rw [PMF.bind_comm (𝒰 Digest)]
  refine congrArg (PMF.bind _) (funext fun ζ => congrArg (PMF.bind _) (funext fun h => ?_))
  simp only [ignores,PMF.bind_const]

def ordered (f : Trial S) (g : State Sid S.Value) (s : S.TapeS) :=
  (𝒰 S.Book).bind fun T => (𝒰 Digest).bind fun h =>
    (𝒰 Nonce).bind fun n => playAt E sid Y ρ f g T (resample s h n)

theorem reorder (f : Trial S)
    (ignores : ∀ T s h noise pads, f T {s,h,noise,pads} = f T {s,h,noise := 0,pads := 0}) :
    compare E sid enc Y ρ f =
      (𝒰 (Base S Sid)).bind fun b => (rest (S := S) enc).eval.bind fun s =>
        ordered E sid Y ρ f (Encoding.fresh sid b (fun x => b (sid,x))) s := by
  unfold compare
  rw [setup_law]
  refine congrArg (PMF.bind _) (funext fun b => ?_)
  unfold ordered
  rw [PMF.bind_comm (rest (S := S) enc).eval]
  refine congrArg (PMF.bind _) (funext fun T => ?_)
  rw [local_fresh]
  refine Eq.trans ?_ (draw_order enc (playAt E sid Y ρ f (Encoding.fresh sid b (fun x => b (sid,x))) T)
    (by intros; unfold playAt; rw [ignores]))
  refine congrArg (PMF.bind _) (funext fun t => ?_)
  dsimp only [playAt]
  rw [compile_foreign sid E _ _ _ (foreign_fresh sid b T (fun x => b (sid,x)))]

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript
