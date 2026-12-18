module

public import QromOT.Grouped.PadRun

/-! # Simultaneous pad replacement at an adaptive classical return -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.PadSwap

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open scoped BigOperators
open Finset

variable {a b : ℕ} {J L Y Ω W R : Type} [Wires W] [Fintype R] [DecidableEq R]
  (decode : Word a → Option (J × L)) (enc : J → L → Y → Word b)
  [Fintype Ω] [DecidableEq Ω]

theorem split_pmf {X : Type} (p : PMF X) (tag : X → Ω) (k : X → PMF Bool) :
    ((p.bind k) true).toReal = ∑ ω, ((p.bind fun x =>
      if tag x = ω then k x else PMF.pure false) true).toReal := by
  rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  simp only [PMF.bind_apply]
  congr 1
  conv => rhs; rw [← tsum_fintype (L := .unconditional _), tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_fintype, sum_eq_single (tag x)]
  · simp
  · intro w _ h
    simp [Ne.symm h, PMF.pure_apply]
  · simp

theorem split_run (ρ : Init W R) (T : J → L → Y) (pre : Prog a b W Ω)
    (post : Ω → Prog a b W Bool) :
    (run decode enc ρ T (pre >>= post) true).toReal =
      ∑ ω, (run decode enc ρ T (pre >>= fun t =>
        if t = ω then post t else pure false) true).toReal := by
  unfold run
  let M := (machine decode enc T).host W
  have eq (k : Ω → Prog a b W Bool) := M.runFrom_bind pre k T
  unfold M at eq
  rw [eq post]
  conv => rhs; arg 2; ext ω; rw [eq (fun t => if t = ω then post t else pure false)]
  simp only [ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [split_pmf _ (fun x => x.1.1) _]
  refine sum_congr rfl fun ω _ => ?_
  congr 3

  funext x
  by_cases h : x.1.1 = ω
  · simp only [h, ↓reduceIte]
  · simp [h]

variable [Fintype L] [AddCommGroup L] [DecidableEq L] [Nonempty (Shift L)]
  [Fintype J] [DecidableEq J] [Fintype Y] [Nonempty Y]

omit [DecidableEq Ω] in
/-- The prefix chooses which seeds to keep. The continuation receives
all the pads and only the retained seeds. Both programs can make quantum
queries. Q bounds their joint query count, independently of local work. -/
theorem two_stage (ρ : Init W R) (keep : Ω → J → Bool)
    (pre : Prog a b W Ω) (post : Ω → (J → Option L × Y) → Prog a b W Bool)
    {Q : ℕ} (hq : ∀ x : Source J L Y, OracleComp.IsCostBounded
      (portCost (fun _ : Query a b => 1)) (pre >>= fun ω => post ω (fakeView (keep ω) x)) Q) :
    |(𝔼 x : Source J L Y, (run decode enc ρ x.2.1
        (pre >>= fun ω => post ω (realView (keep ω) x.1 x.2.1)) true).toReal) -
     (𝔼 x : Source J L Y, (run decode enc ρ x.2.1
        (pre >>= fun ω => post ω (fakeView (keep ω) x)) true).toReal)| ≤
         Q * 2 / √(Fintype.card (Shift L)) := by
  classical
  let f (ω : Ω) (T : J → L → Y) (v : J → Option L × Y) :=
    (run decode enc ρ T (pre >>= fun t => if t = ω then post ω v else pure false) true).toReal
  have cut (T : J → L → Y) (v : Ω → J → Option L × Y) :
      (run decode enc ρ T (pre >>= fun ω => post ω (v ω)) true).toReal =
        ∑ ω, f ω T (v ω) := by
    rw [split_run]
    refine sum_congr rfl fun ω _ => ?_
    unfold f
    have he : (fun t => if t = ω then post t (v t) else (pure false : Prog a b W Bool)) =
        (fun t => if t = ω then post ω (v ω) else pure false) := by
      funext t; split <;> simp_all only
    rw [he]
  have hreal (x : Source J L Y) := cut x.2.1 (fun ω => realView (keep ω) x.1 x.2.1)
  have hfake (x : Source J L Y) := cut x.2.1 (fun ω => fakeView (keep ω) x)
  simp_rw [hreal, hfake]
  exact pad_bound decode enc ρ keep f _ hq fun x T => cut T (fun ω => fakeView (keep ω) x)

end QromOT.BatchOT.Grouped.PadSwap
