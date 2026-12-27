import QromOT.Grouped.EightStop
import QromOT.Grouped.FiniteCut

/-! # The post-response test on the saved quantum device -/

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
set_option maxHeartbeats 320000

variable {S : Suite}
open LateSlots
namespace Stop

variable {Sid W Ref : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)
    (T : S.Book) (anchor : Strategy S)

def atKey (a : S.ReplyMsg × Late S) : Strategy S := ⟨fun _ => a.1, fun _ => a.2⟩

/-- All later network calls use only the saved first packet. -/
theorem freeze (V : S.KeysMsg → S.Book) (f : Strategy S) (k : S.KeysMsg)
    (Y : E.CallerProgram W Bool) (x : Log S) (g : GlobalState S Sid) (hx : keyOf x = some k) :
    E.compile sid (switch T V) (action f) Y x g =
      E.compile sid (fun _ => V k) (action (atKey (f.first k,f.last k))) Y x g := by
  let a := atKey (S := S) (f.first k,f.last k)
  unfold compile
  induction Y using OracleComp.induction generalizing x g with
  | pure => rfl
  | query_bind q next ih =>
    change E.compileWith _ _ _ _ (.liftBind q next) _ _ =
      E.compileWith _ _ _ _ (.liftBind q next) _ _
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [compileWith,compileWith]
    · exact congrArg _ (funext fun r => ih r _ _ hx)
    · exact congrArg _ (funext fun r => ih r _ _ hx)
    · have keep : keyOf (action f i x).2 = some k := by
        rcases (progresses f i x).keys with h|h
        · rw [hx] at h; cases h
        · exact h.symm.trans hx
      have same := step_eq f a i x (out_eq k f a rfl rfl _ keep)
      rw [← same]
      exact ih _ _ _ keep
    · have table_eq : switch T V x = V k := by
        rcases x with ⟨_|_|_,_⟩ <;> simp [keyOf] at hx <;> subst k <;> rfl
      rw [table_eq]
      exact congrArg _ (funext fun _ => ih () _ _ hx)
    · exact ih _ _ _ hx

def tail (p : Pending E W) (book : S.Book) (a : S.ReplyMsg × Late S) :=
  E.compile sid (fun _ => book) (action (atKey a)) (p.next (atKey a)) p.log p.state

theorem resume_eq (V : S.KeysMsg → S.Book) (f : Strategy S) (p : Pending E W) :
    resume E sid T V f (.inr p) =
      tail E sid p (V p.key) (f.first p.key,f.last p.key) := by
  simp only [resume,tail]
  rw [freeze E sid T V f _ _ _ _ p.eq,
    p.depends f (atKey (f.first p.key,f.last p.key)) rfl rfl]

variable [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Y : E.CallerProgram W Bool) (g : GlobalState S Sid) (ρ : Device W Ref)

abbrev Snap (E : S.Encoding Sid) (W Ref : Type) [Wires W] [Fintype Ref] :=
  Exit E W × Device W Ref

def packet : Snap E W Ref → Option S.KeysMsg
  | (.inl _,_) => none
  | (.inr p,_) => some p.key

def weight := (law E sid T anchor Y {} g ρ).map (packet E)

variable {D : Type} [Fintype D] (μ : PMF D)
abbrev Scene (S : Suite) := (S.KeysMsg → S.Book) × Strategy S

def prob (F : D → Scene S) :=
  average μ fun d => score sid E Y ρ g (switch T (F d).1) (F d).2

def later (F : D → Scene S) (u : Snap E W Ref) :=
  μ.bind fun d => closed (resume E sid T (F d).1 (F d).2 u.1) u.2

theorem factor (F : D → Scene S) :
    prob E sid T Y g ρ μ F =
      ((law E sid T anchor Y {} g ρ).bind (later E sid T μ F) true).toReal := by
  unfold later
  rw [PMF.bind_comm, bind_apply_toReal]
  unfold prob
  refine congrArg (average _) (funext fun d => ?_)
  simp only [score,splice E sid T anchor _ _ _ {} g rfl,closed,
    ProbOracleComp.runWith_bind,PMF.map_bind,law]

theorem weighted {X : Type} [Fintype X] (p : PMF X) {u v c : X → ℝ}
    (h : ∀ x, |u x - v x| ≤ c x) : |average p u - average p v| ≤ average p c := by
  rw [average,average,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (h i) ENNReal.toReal_nonneg

def test (F : D → Scene S) (p : Pending E W) (ψ : Device W Ref) :=
  average μ fun d => (closed (tail E sid p ((F d).1 p.key)
    ((F d).2.first p.key, (F d).2.last p.key)) ψ true).toReal

private theorem charge {X K : Type} [Fintype K] (L : PMF X) (fin : L.support.Finite)
    (f h : X → PMF Bool) (key : X → K) (cost : K → ℝ)
    (ok : ∀ x ∈ L.support, |(f x true).toReal - (h x true).toReal| ≤ cost (key x)) :
    |(L.bind f true).toReal - (L.bind h true).toReal| ≤ average (L.map key) cost := by
  let _ : Fintype L.support := fin.fintype
  let r : X → L.support :=
    fun u => if hu : u ∈ L.support then ⟨u,hu⟩ else L.support_nonempty.to_subtype.some
  have eq : L = (L.map r).map Subtype.val := by
    rw [PMF.map_comp]
    exact (map_congr_on_support _ _ id (by
      intro x hx; simp only [Function.comp_apply,r,dite_eq_left hx,id_eq])).trans (PMF.map_id L) |>.symm
  let m := L.map r
  have bind (a : X → PMF Bool) : L.bind a = m.bind (fun u => a u.val) :=
    (congrArg (fun p : PMF X => p.bind a) eq).trans (PMF.bind_map ..)
  have push : L.map key = m.map (fun u => key u.val) :=
    (congrArg (fun p : PMF X => p.map key) eq).trans (PMF.map_comp ..)
  rw [bind f,bind h,push,average_map,bind_apply_toReal,bind_apply_toReal]
  exact weighted m fun u => ok _ u.property

theorem of_suffix {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (F H : D → Scene S) (ε : S.KeysMsg → ℝ)
    (h : ∀ (p : Pending E W) (ψ : Device W Ref), Bounded E Q (.inr p) →
       |test E sid μ F p ψ - test E sid μ H p ψ| ≤ ε p.key) :
    |prob E sid T Y g ρ μ F - prob E sid T Y g ρ μ H| ≤
      average (weight E sid T anchor Y g ρ) (fun a => (a.map ε).getD 0) := by
  rw [factor E sid T anchor,factor E sid T anchor]
  unfold weight
  refine charge _ (Shape.Encoding.cut_finite (cut E sid T anchor Y {} g) ρ) _ _ _ _ ?_
  rintro ⟨a|p,ψ⟩ hu
  · simp [later,resume,packet]
  · simp only [later,resume_eq,bind_apply_toReal,packet,Option.map_some,
      Option.getD_some]
    exact h p ψ (residual E sid T anchor Y hq {} g ρ _ hu)
end Stop

end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
