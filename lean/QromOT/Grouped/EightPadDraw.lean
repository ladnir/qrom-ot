import QromOT.Grouped.EightPadAnswer
import QromOT.Grouped.SaltedEight

/-! # The sender draws exactly the joint head and eight tails -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable {S : Suite}
namespace Stop


variable (T : S.Book) (t : Split.Local S) (k : S.KeysMsg)

def groupKeys (d : Shifts) (i : S.G) : Keys := fun a =>
  (layout.openKey ((table T).outer i) ((table T).inner i) (k i) a,d a)

def jointDraw : Draw Shifts S.G Coins Head :=
  fun d i => Ring.draw ((table T).matrix i) (table T).offset (groupKeys T k d i)

def buildPacket (x : View8 S) (m : Array8 S) : Body S.G where
  ξ := t.s.ξ
  η := t.s.η
  heads := fun i => (x.2 i).1
  hints := fun i => (x.2 i).2.1
  masks := fun i a => m i a.val

def responses (o : Obs S) : S.ReplyMsg × Late S :=
  let f := present T t (fun _ => o)
  (f.first k,f.last k)

variable (order : Order S) (y : Fresh S) (r : S.G → Coins)

theorem draw_eq (i : S.G) :
    drawn (table (inject t.s.ξ T y)) (replace t r).s k i =
    jointDraw T k y.1 i (r i) := by
  have hk : keys (table (inject t.s.ξ T y)) (replace t r).s k i = groupKeys T k y.1 i := by
    funext a
    refine Prod.ext rfl ?_
    simp [keys,groupKeys,table,inject,replace]
  unfold drawn
  rw [hk]
  rfl

theorem streams_eq :
    streams (table (inject t.s.ξ T y)) S.parity (replace t r).s k =
    Eight.direct S.parity (jointDraw T k) y r := by
  funext i a
  unfold streams parts
  rw [draw_eq]
  simp only [Eight.direct,table,inject,replace,↓reduceIte]

def obs (sim : Bool) : Obs S :=
  let v := Eight.direct S.parity (jointDraw T k) y r
  (buildPacket t (Eight.observe order S.parity (jointDraw T k) y r)
    (MaskTranslation.masks id 0 v (if sim then γ T t k else t.s.difference)),
    MaskTranslation.slots S.π 0 v (t.s.difference + γ T t k))

theorem obs_eq (sim : Bool) :
    real (inject t.s.ξ T y) (replace t r) sim k = obs T t k order y r sim := by
  unfold real MaskGame.observe pack raw body parts
  simp only [streams_eq,draw_eq]
  rfl

variable {Sid W Ref : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)
    [Wires W] [Fintype Ref] [DecidableEq Ref] (p : Pending E W) (ψ : Device W Ref)

def measured (sim : Bool) :=
  let o := obs T t p.key order y r sim
  (closed (tail E sid p (Split.install (inject t.s.ξ T y) o.1 t.h)
    (responses T t p.key o)) ψ true).toReal

theorem test_eq (sim : Bool) (μ : PMF (S.G → Coins)) :
    test E sid (draw μ) (actualScene t T sim) p ψ =
    𝔼 y, average μ fun r => measured T t order y r E sid p ψ sim := by
  let F := fun (U : S.Book) (c : S.G → Coins) =>
    let l := replace t c
    let o := real U l sim p.key
    (closed (tail E sid p (Split.install U o.1 t.h) (responses U l p.key o)) ψ true).toReal
  have e : test E sid (draw μ) (actualScene t T sim) p ψ =
      average μ fun r => 𝔼 U, F (refresh t.s.ξ T U) r := by
    unfold test draw
    simp only [average_bind,average_map,average_uniform]
    refine congrArg (average μ) (funext fun c => expect_congr rfl fun U _ => ?_)
    rw [← expect_const (s := (univ : Finset (Array8 S))) univ_nonempty (F _ c)]
    exact expect_congr rfl fun v _ => rfl
  rw [e]
  have swap (f : Fresh S → (S.G → Coins) → ℝ) :
      (𝔼 y, average μ (f y)) = average μ (fun c => 𝔼 y, f y c) := by
    simpa only [average_uniform] using average_comm (𝒰 (Fresh S)) μ f
  rw [swap]
  refine congrArg (average μ) (funext fun c => ?_)
  rw [uniform_slice t.s.ξ T (fun U => F U c)]
  refine expect_congr rfl fun z _ => ?_
  dsimp only [F,measured]
  rw [obs_eq T t p.key order z c]
  rfl

end Stop
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
