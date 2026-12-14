import EchoOT.BatchOT.Global.ReceiverHybridSource

/-! # The target binding table inside the global initializer -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverTableLaw
open Cslib EchoOT.BatchOTq Programmable FourPort FixedTables
open Receiver.Bind ReceiverHybridSource
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {P : Params} {Sid α : Type} [ds : DecidableEq Sid]

/-- Replace exactly one session's binding table, preserving every other table. -/
def putBind (base : Sid → Tables P) (sid : Sid) (H : P.BindTable) : Sid → Tables P :=
  Function.update base sid { base sid with bind := H }

theorem put_twice (T : Sid → Tables P) (sid : Sid) (K G : P.BindTable) :
    putBind (putBind T sid K) sid G = putBind T sid G := by
  simp [putBind,Function.update_idem]

theorem splice_put (T : Sid → Tables P) (sid : Sid) (n : P.Salt) (K G : P.BindTable) :
    shadowSplice (putBind T sid K) sid n G =
      putBind T sid ((saltSlice P n).piecewise G K) := by
  simp [shadowSplice,putBind,Function.update_idem]

set_option maxHeartbeats 1800000 in
/-- Expose a separately sampled target bind table in the *actual* independent
global law. The observer may depend jointly on all SIDs and all four ports. -/
theorem target_resample [Fintype Sid] [Nonempty P.Table] [Nonempty P.Seed]
    (sid : Sid) (f : (Sid → Tables P) → PMF α) :
    (independentTables P Sid).eval.bind f =
      (independentTables P Sid).eval.bind fun t =>
        (𝒰 P.BindTable).bind fun k => f (putBind t sid k) := by
  have hd : ds = (fun s t : Sid => Classical.propDecidable (s = t)) := Subsingleton.elim _ _
  subst ds
  classical
  simp only [independentTables, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_bind, PMF.pure_bind]
  refine congrArg (PMF.bind _) (funext fun main => ?_)
  let t (bind : Sid → P.BindTable) (first : Sid → P.Flight1 → BitVec P.wb)
      (challenge : Sid → FS.Digests P → P.Seed) (s : Sid) : Tables P :=
    ⟨main s,bind s,first s,challenge s⟩
  have upd (B : Sid → P.BindTable) (first challenge) (K : P.BindTable) :
      t (Function.update B sid K) first challenge = putBind (t B first challenge) sid K := by
    funext s
    by_cases e : s = sid
    · subst s; simp [t,putBind]
    · simp [t,putBind,Function.update_of_ne e]
  have h := unif_point_resample sid (fun (B : Sid → P.BindTable) _ =>
    (𝒰 (Sid → P.Flight1 → BitVec P.wb)).bind fun first =>
    (𝒰 (Sid → FS.Digests P → P.Seed)).bind fun challenge => f (t B first challenge))
  simp only [upd] at h
  refine h.trans ?_
  apply congrArg (PMF.bind _)
  funext B
  rw [PMF.bind_comm (𝒰 P.BindTable) (𝒰 (Sid → P.Flight1 → BitVec P.wb))]
  apply congrArg (PMF.bind _)
  funext first
  rw [PMF.bind_comm (𝒰 P.BindTable) (𝒰 (Sid → FS.Digests P → P.Seed))]

/-- Switch which of two independent tables supplies the hidden salt slice.
The first argument to the observer is the post-trigger bank, the second is
the bank accessible to arbitrary pre-trigger public queries. -/
theorem swap_hidden [Fintype Sid] [Nonempty P.Table] [Nonempty P.Seed]
    (sid : Sid) (n : P.Salt) (f : (Sid → Tables P) → (Sid → Tables P) → PMF α) :
    ((independentTables P Sid).eval.bind fun T => (𝒰 P.BindTable).bind fun U =>
      f T (shadowSplice T sid n U)) =
    (independentTables P Sid).eval.bind fun T => (𝒰 P.BindTable).bind fun G =>
      f (shadowSplice T sid n G) T := by
  rw [target_resample sid (fun T => (𝒰 P.BindTable).bind fun U => f T (shadowSplice T sid n U)),
      target_resample sid (fun T => (𝒰 P.BindTable).bind fun G => f (shadowSplice T sid n G) T)]
  apply congrArg (PMF.bind _)
  funext T
  simp only [splice_put]
  exact shadow_change (saltSlice P n) (Equiv.refl P.Packet)
    (fun H U => f (putBind T sid H) (putBind T sid U))

end EchoOT.BatchOT.Global.ReceiverTableLaw
