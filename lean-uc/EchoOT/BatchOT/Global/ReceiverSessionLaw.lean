import EchoOT.BatchOT.Global.ReceiverTableLaw

/-! # Independent sampling of the four target domains inside the global bank -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverSessionLaw
open Cslib EchoOT.BatchOTq Programmable FourPort FixedTables
open Receiver.Bind
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {Sid X Y V : Type} [ds : DecidableEq Sid]

/-- For any joint observer, the selected coordinate may be overwritten by
an independent sample from the single-session law. -/
private def Splits (sid : Sid) (many : PMF (Sid → X)) (one : PMF X) : Prop :=
  ∀ {O : Type} (f : (Sid → X) → PMF O),
    many.bind f = many.bind fun b => one.bind fun x => f (Function.update b sid x)

private theorem uniform_splits [Fintype Sid] [Fintype X] [Nonempty X] (sid : Sid) :
    Splits sid (𝒰 (Sid → X)) (𝒰 X) := by
  intro O f
  exact unif_point_resample sid (fun b _ => f b)

private def pairLaw (combine : X → Y → V) (p : PMF X) (q : PMF Y) : PMF V :=
  p.bind fun x => q.bind fun y => PMF.pure (combine x y)

private theorem join {sid : Sid} {M : PMF (Sid → X)} {m : PMF X}
    {N : PMF (Sid → Y)} {n : PMF Y} (hM : Splits sid M m) (hN : Splits sid N n)
    (g : X → Y → V) :
    Splits sid (pairLaw (fun x y s => g (x s) (y s)) M N) (pairLaw g m n) := by
  intro O f
  simp only [pairLaw, PMF.bind_bind, PMF.pure_bind]
  rw [hM (fun x => N.bind fun y => f (fun s => g (x s) (y s)))]
  apply congrArg (PMF.bind M)
  funext x
  rw [PMF.bind_comm m N]
  rw [hN (fun y => m.bind fun u => f (fun s => g ((Function.update x sid u) s) (y s)))]
  apply congrArg (PMF.bind N)
  funext y
  rw [PMF.bind_comm n m]
  congr 1
  funext u
  congr 1
  funext v
  apply congrArg f
  funext s
  by_cases h : s = sid
  · subst s; simp
  · simp [Function.update_of_ne h]

/-- A single independent quadruple in the same domain order as the global initializer. -/
def single (P : Params) [Nonempty P.Table] [Nonempty P.Seed] : PMF (Tables P) :=
  (𝒰 P.Table).bind fun main =>
  (𝒰 P.BindTable).bind fun bind =>
  (𝒰 (P.Flight1 → BitVec P.wb)).bind fun first =>
  (𝒰 (FS.Digests P → P.Seed)).bind fun challenge =>
    PMF.pure ⟨main, bind, first, challenge⟩

set_option maxHeartbeats 1800000 in
/-- The native initializer splits simultaneously on the four ports of one SID.
The continuation may use the entire resulting bank, including coherent queries
across the target and all other sessions. -/
theorem resample {P : Params} [Fintype Sid] [Nonempty P.Table] [Nonempty P.Seed]
    (sid : Sid) {O : Type} (f : (Sid → Tables P) → PMF O) :
    (independentTables P Sid).eval.bind f =
      (independentTables P Sid).eval.bind fun base => (single P).bind fun t =>
        f (Function.update base sid t) := by
  have hd : ds = (fun s t : Sid => Classical.propDecidable (s = t)) := Subsingleton.elim _ _
  subst ds
  classical
  have h := join (uniform_splits (X := P.Table) sid)
    (join (uniform_splits (X := P.BindTable) sid)
      (join (uniform_splits (X := P.Flight1 → BitVec P.wb) sid)
        (uniform_splits (X := FS.Digests P → P.Seed) sid) Prod.mk) Prod.mk)
    (fun main r => (⟨main,r.1,r.2.1,r.2.2⟩ : Tables P)) f
  simp only [pairLaw, PMF.bind_bind, PMF.pure_bind] at h
  simp only [independentTables, single, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  exact h

end EchoOT.BatchOT.Global.ReceiverSessionLaw
