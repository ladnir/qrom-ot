import QromOT.Grouped.EightStopLaw

/-! # Fresh pads and shifts at the actual stopping point -/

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
open LateSlots
namespace Stop
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

def refresh (n : Nonce) (T R : S.Book) : S.Book :=
  fun a => if nonceOf a = some n then R a else T a

theorem invisible (n : Nonce) (T R : S.Book) :
    conceal (refresh n T R) n = conceal T n := by
  funext a
  by_cases h : nonceOf a = some n
  · rcases a with ⟨p,i⟩
    cases p <;> simp [nonceOf] at h
    all_goals simp [conceal,h]
  · rw [off _ n a h,off T n a h]
    exact ite_eq_right h

theorem redraw (n : Nonce) (f : S.Book → ℝ) :
    (𝔼 T, f T) = 𝔼 T, 𝔼 R, f (refresh n T R) := by
  let flip : S.Book × S.Book → S.Book × S.Book :=
    fun a => (refresh n a.1 a.2,refresh n a.2 a.1)
  have inv : Function.Involutive flip := by
    intro a
    apply Prod.ext <;> funext x <;> by_cases h : nonceOf x = some n <;> simp [flip,refresh,h]
  have h := Fintype.expect_equiv inv.toPerm (fun a => f (flip a).1) (fun a => f a.1) (fun _ => rfl)
  simp only [QromOT.BatchOTq.expect_prod,expect_const univ_nonempty] at h
  exact h.symm

variable (μ : PMF (S.G → Coins)) (b : Retain S) (sim : Bool) (t : Split.Local S)
abbrev Draws (S : Suite) := (S.G → Coins) × S.Book × Array8 S

def draw : PMF (Draws S) :=
  μ.bind fun r => (𝒰 S.Book).bind fun R => (𝒰 (Array8 S)).map fun v => (r,R,v)

def replace (r : S.G → Coins) : Split.Local S := {t with s := {t.s with coins := r}}

def scene (T : S.Book) (detached : Bool) (d : Draws S) : Scene S :=
  let U := refresh t.s.ξ T d.2.1
  let l := replace t d.1
  let F := if detached then randomize U l b sim d.2.2 else real U l sim
  (books U l F,present U l F)

def point (detached : Bool) :=
  average μ fun r => 𝔼 T, 𝔼 v, played sid E Y ρ g T (replace t r)
    (if detached then freshPads b sim v else early sim)

theorem point_eq (detached : Bool) :
    point sid E Y ρ g μ b sim t detached =
      𝔼 T, prob E sid (conceal T t.s.ξ) Y g ρ (draw μ) (scene b sim t T detached) := by
  unfold point prob draw
  simp only [average_bind,average_map,average_uniform]
  have commute (f : S.Book → (S.G → Coins) → ℝ) : (𝔼 T, average μ (f T)) =
      average μ (fun r => 𝔼 T, f T r) := by
    simpa only [average_uniform] using average_comm (𝒰 S.Book) μ f
  rw [commute]
  refine congrArg (average μ) (funext fun r => ?_)
  rw [redraw t.s.ξ]
  refine expect_congr rfl fun T _ => expect_congr rfl fun R _ => expect_congr rfl fun v _ => ?_
  cases detached <;> simp only [played,early,freshPads,replace,invisible,scene,↓reduceIte,
    Bool.false_eq_true]

def SuffixBound (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] (Q : ℕ) (T : S.Book) (ε : S.KeysMsg → ℝ) :=
  ∀ (p : Pending E W) (ψ : Device W Ref), Bounded E Q (.inr p) →
    |test E sid (draw μ) (scene b sim t T false) p ψ -
     test E sid (draw μ) (scene b sim t T true) p ψ| ≤ ε p.key

theorem point_bound {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (ε : S.Book → S.KeysMsg → ℝ)
    (ok : ∀ T, SuffixBound sid E μ b sim t W Ref Q T (ε T)) :
    |point sid E Y ρ g μ b sim t false - point sid E Y ρ g μ b sim t true| ≤
      𝔼 T, average (weight E sid (conceal T t.s.ξ) (actual T t.s) Y g ρ)
        (fun x => (x.map (ε T)).getD 0) := by
  rw [point_eq,point_eq]
  simp only [← average_uniform]
  exact weighted _ fun T => of_suffix E sid _ _ Y g ρ _ hq _ _ _ (ok T)
end Stop

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
