import QromOT.Grouped.BindBound
import QromOT.Grouped.ClosedTail

/-! # Stopping at the first key message

Every contribution at a fixed key is bounded by the chance of reaching
that key, even if the entire continuation depends on it.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

variable (T : S.Table) (r : Strategy S)

def watch : E.Route W (Log S) Bool (Option S.First) := fun i _ x _ =>
  match keyOf (action r i x).2 with
  | none => .inl (action r i x)
  | some k => .inr (some k)

def prefixKeys (x : Log S) :=
  E.compileWith sid (fun _ => T) (watch E r) (fun _ => none) Y x g

def reach := closed (prefixKeys sid E Y g T r {}) ρ

theorem mono_event {α β γ : Type} (p : PMF α) (f : α → PMF β) (h : α → PMF γ)
    (b : β) (c : γ) (he : ∀ a, f a b ≤ h a c) : p.bind f b ≤ p.bind h c := by
  simp only [PMF.bind_apply]
  exact tsum_le_tsum fun a => mul_le_mul_right (he a) _

theorem pre_eq (i : _) (x : Log S) (hx : keyOf (action r i x).2 = none) (f : Strategy S) :
    action r i x = action f i x := by
  apply step_eq
  generalize (action r i x).2 = y at *
  rcases y with ⟨_|_|_,_⟩ <;> first | rfl | cases hx

theorem miss (k : S.First) (v : Log S → S.Table) (f : Strategy S)
    (x : Log S) (hx : keyOf x ≠ none) (hn : keyOf x ≠ some k) :
    E.piece sid v (action f) Y x g ρ keyOf (some k) = PMF.pure false := by
  refine inactive E sid v _ keyOf _ (fun y => keyOf y = none ∨ keyOf y = some k)
    (fun _ he => .inr he) ?_ Y x g ρ (not_or.mpr ⟨hx,hn⟩)
  intro i y hy
  rcases (progresses f i y).keys with e|e
  · exact .inl e
  · rw [e]; exact hy

theorem hit (k : S.First) (U : S.First → S.Table) (f : Strategy S)
    (x : Log S) (hx : keyOf x = none) :
    E.piece sid (switch T U) (action f) Y x g ρ keyOf (some k) true ≤
      closed (prefixKeys sid E Y g T r x) ρ (some k) := by
  change observe (closedHandler W) (E.terminal sid _ _ _ Y x g) ρ true ≤
    observe (closedHandler W) (E.compileWith sid _ _ _ Y x g) ρ (some k)
  induction Y using OracleComp.induction generalizing x g ρ with
  | pure y =>
    change observe (closedHandler W) (pure (if keyOf x = some k then y else false)) ρ true ≤ _
    simp [observe,hx]
  | query_bind q next ih =>
    change observe (closedHandler W) (E.terminal sid _ _ _ (.liftBind q next) x g) ρ true ≤
      observe (closedHandler W) (E.compileWith sid _ _ _ (.liftBind q next) x g) ρ (some k)
    rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rw [terminal,compileWith]
    · rw [obs_draw,obs_draw]
      exact mono_event _ _ _ _ _ fun a => ih a _ _ _ hx
    · rw [obs_step,obs_step]
      exact mono_event _ _ _ _ _ fun a => ih a.1 a.2 _ _ hx
    · unfold watch
      cases hh : keyOf (action r i x).2 with
      | none =>
        rw [← pre_eq r i x hh f]
        exact ih _ _ _ _ hh
      | some j =>
        have hf : keyOf (action f i x).2 = some j := by rw [step_state f r,hh]
        by_cases hj : j = k
        · subst j
          simp only [observe,ProbOracleComp.runWith_pure,PMF.pure_map,PMF.pure_apply,↓reduceIte]
          exact PMF.coe_le_one _ _
        · have h := miss sid E (next (action f i x).1) ρ g k (switch T U) f (action f i x).2
            (by simp [hf]) (by simp [hf,hj])
          exact le_trans (congrArg (fun p : PMF Bool => p true) h).le (by simp)
    · have hv : switch T U x = T := by
        rcases x with ⟨_|_|_,_⟩ <;> first | rfl | cases hx
      rw [obs_step,obs_step,hv]
      exact mono_event _ _ _ _ _ fun a => ih () a.2 _ _ hx
    · exact ih _ _ _ _ hx

theorem part_le (k : S.First) (U : S.First → S.Table) (f : Strategy S) :
    part sid E Y ρ g keyOf (some k) (switch T U) f ≤
      (reach sid E Y ρ g T r (some k)).toReal :=
  ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hit sid E Y ρ g T r k U f {} rfl)

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
