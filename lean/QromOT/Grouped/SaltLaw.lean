module

public import QromOT.Grouped.SaltQuery
public import QromOT.Common.Basic

/-! # Adaptive digest replacement after hiding a salt slice -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.SaltQuery

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open PadSwap Finset
open scoped BigOperators Classical

variable {N X Y W R Ω : Type} [DecidableEq N] [DecidableEq X]
  [Wires W] [Fintype R] [DecidableEq R]

def put (T : N → X → Y) (n : N) (x : X) (v : Y) :=
  Function.update T n (Function.update (T n) x v)

def exchange (n : N) (x : X) : Equiv.Perm ((N → X → Y) × Y) :=
  (show Function.Involutive (fun p : (N → X → Y) × Y =>
    (put p.1 n x p.2, p.1 n x)) by
      rintro ⟨T,h⟩
      simp [put]).toPerm

theorem split [Fintype Ω] (ρ : Init W R) (pre : Closed W Ω) (post : Ω → Closed W Bool) :
    score ρ (pre >>= post) =
      ∑ ω, score ρ (pre >>= fun t => if t = ω then post ω else pure false) := by
  unfold score
  simp only [ProbOracleComp.runWith_bind, PMF.map_bind]
  rw [split_pmf _ Prod.fst _]
  refine sum_congr rfl fun ω _ => ?_
  congr 3
  funext x
  by_cases h : x.1 = ω
  · simp [h]
  · simp [h]

variable [Fintype N] [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Ω]

/-- The packet can be chosen after seeing the other slices. Once the slice
at n has been blanked, the cell used for the packet can be swapped with an
independent digest. The proof splits only on the classical packet choice. -/
theorem resample (ρ : Init W R) (n : N) (v : X → Y) (pick : Ω → X)
    (pre : (N → X → Y) → Closed W Ω)
    (post : (N → X → Y) → Ω → Closed W Bool) :
    (𝔼 T : N → X → Y, score ρ (pre (Function.update T n v) >>= post T)) =
    (𝔼 T : N → X → Y, 𝔼 h : Y, score ρ (pre (Function.update T n v) >>= fun ω =>
      post (put T n (pick ω) h) ω)) := by
  conv_lhs => arg 2; ext T; rw [split ρ]
  conv_rhs => arg 2; ext T; arg 2; ext h; rw [split ρ]
  simp only [expect_sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  let f (T : N → X → Y) := score ρ (pre (Function.update T n v) >>= fun t =>
    if t = ω then post T ω else pure false)
  have he := Fintype.expect_equiv (exchange (Y := Y) n (pick ω))
    (fun p => score ρ (pre (Function.update p.1 n v) >>= fun t =>
      if t = ω then post (put p.1 n (pick ω) p.2) ω else pure false))
    (fun p => f p.1) (by
      intro p
      change _ = f (put p.1 n (pick ω) p.2)
      simp only [f, put, Function.update_idem])
  simp only [QromOT.BatchOTq.expect_prod, expect_const univ_nonempty] at he
  exact he.symm

end QromOT.BatchOT.Grouped.SaltQuery
