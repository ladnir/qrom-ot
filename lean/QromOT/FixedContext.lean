/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Probability.Product.Resample

/-! # A fixed row context for the two OT product reductions

The context may depend on the test and the parameter. The caller must bound its
encoded length and certify the algorithm that inserts the single live challenge.
-/

namespace QromOT

open Cslib Cslib.Crypto Cslib.Crypto.Game Cslib.Probability
open scoped NNReal

variable {X : Type} [Finite X] {n : ℕ}

/-- Explicit loss for one coordinate and one deterministic context. -/
theorem exists_fixed_context [Nonempty X] [NeZero n] (p q : PMF X)
    (test : (Fin n → X) → Game) :
    ∃ c : Fin n × (Fin n → X),
      advantage ((PMF.pi fun _ : Fin n => p).bind test)
        ((PMF.pi fun _ : Fin n => q).bind test) ≤
      n * advantage (p.bind fun x => test (Function.update c.2 c.1 x))
        (q.bind fun x => test (Function.update c.2 c.1 x)) := by
  classical
  let := Fintype.ofFinite X
  let gap (c : Fin n × (Fin n → X)) :=
    advantage (p.bind fun x => test (Function.update c.2 c.1 x))
      (q.bind fun x => test (Function.update c.2 c.1 x))
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ gap Finset.univ_nonempty
  refine ⟨c, ?_⟩
  let a : Fin n → PMF X := fun _ => p
  let b : Fin n → PMF X := fun _ => q
  let run (ds : Fin n → PMF X) := (PMF.pi ds).bind test
  suffices h : advantage (run (hybridFamily a b 0)) (run (hybridFamily a b n)) ≤
      n * gap c by simpa only [hybridFamily_zero, hybridFamily_self] using h
  apply advantage_hybrid_le (fun j => run (hybridFamily a b j))
  intro j hj
  let i : Fin n := ⟨j, hj⟩
  let ds := hybridFamily a b j
  change advantage (run ds) (run (hybridFamily a b (i.val + 1))) ≤ gap c
  have hreal : Function.update ds i p = ds := update_hybridFamily_real a b i
  rw [← update_hybridFamily_ideal a b i, ← hreal]
  unfold run
  rw [← PMF.bind_pi_function_update, ← PMF.bind_pi_function_update,
    PMF.bind_comm p, PMF.bind_comm q]
  exact NNReal.coe_le_coe.mp (advantage_bind_le _ _ _ fun x =>
    NNReal.coe_le_coe.mpr (hc (i, x) (Finset.mem_univ _)))

end QromOT
