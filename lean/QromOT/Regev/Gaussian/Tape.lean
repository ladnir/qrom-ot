import QromOT.Regev.Gaussian.Input
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Probability.PMF.Uniform

/-! # Fixed coin tape for the centered discrete Gaussian sampler -/

noncomputable section

namespace QromOT.BatchOT.FS.GaussianSampler

open Cslib Cslib.Probability
open Turing.MultiTapeTM ComputableInPolyTime
open scoped SampleZInput

attribute [local irreducible] SampleZInput.enc encRat encNat encUnary

private theorem input_ppt : ComputableInPolyTime input encUnary SampleZInput.enc := by
  have hn : ComputableInPolyTime (fun k : ℕ => k + 1) encUnary encUnary :=
    unary_add' id' (const 1)
  have hw := unary_add' (unary_mul' (const 2) hn) (const 6)
  have hk := rat_natCast.comp (unary_to_binary.comp (id' (encIn := encUnary)))
  have hs := rat_pow' (rat_mul' (const 4) (rat_add' hk (const 1))) (const 2)
  exact SampleZInput.enc_mk_polyTime hs (const 0) hn
    (unary_mul' (const 8) hw) (unary_mul' (unary_mul' (const 16) hw) hn)

attribute [local irreducible] sampleZ input

private theorem sample_ppt :
    IsPPTOn encUnary encIntBin (fun k => sampleZ (input k)) :=
  isPPTOn_sampleZ.preprocess input_ppt

private structure CoinWitness where
  coefficient : ℕ
  degree : ℕ
  evaluate : ℕ → List Bool → ℤ
  efficient : ComputableInPolyTime (fun x : ℕ × List Bool => evaluate x.1 x.2)
    (encProd encUnary encBits) encIntBin
  supported : ∀ k coins, evaluate k coins ∈ (ProbComp.eval (sampleZ (input k))).support
  law : ∀ k length, coefficient * ((encUnary k).length + 1) ^ degree ≤ length →
    ProbComp.eval (sampleZ (input k)) = (BitString.uniformList length).map (evaluate k)

private def witness : CoinWitness := Classical.choice (show Nonempty CoinWitness from by
  obtain ⟨c, d, f, hf, hs, h⟩ := sample_ppt.exists_total_seeded_evaluator
  exact ⟨c, d, f, hf, hs, h⟩)

attribute [local irreducible] witness

/-- Number of fair bits used by the deterministic replay of the strict-PPT sampler. -/
def tape (k : ℕ) : ℕ := witness.coefficient * (k + 1) ^ witness.degree

theorem tape_ppt : ComputableInPolyTime tape encUnary encUnary :=
  unary_mul' (const witness.coefficient) ((unary_pow witness.degree).comp (unary_add' id' (const 1)))

/-- Deterministically replay the sampler using the supplied coin tape. -/
def draw : ℕ → List Bool → ℤ := witness.evaluate

theorem draw_ppt : ComputableInPolyTime (fun x : ℕ × List Bool => draw x.1 x.2)
    (encProd encUnary encBits) encIntBin :=
  witness.efficient

theorem draw_mem_support (k : ℕ) (coins : List Bool) :
    draw k coins ∈ (ProbComp.eval (sampleZ (input k))).support := by
  simpa only [draw] using witness.supported k coins

theorem draw_uniformList (k length : ℕ) (h : tape k ≤ length) :
    (BitString.uniformList length).map (draw k) = ProbComp.eval (sampleZ (input k)) := by
  have hlen : (encUnary k).length = k := by simp only [encUnary_apply, List.length_replicate]
  exact (witness.law k length (by simpa only [tape, hlen] using h)).symm

private def bitEquiv : ZMod 2 ≃ Bool where
  toFun b := decide (b = 1)
  invFun b := if b then 1 else 0
  left_inv b := by fin_cases b <;> rfl
  right_inv b := by cases b <;> rfl

/-- Uniform binary words realize the capped sampler's exact law. -/
theorem draw_law (k : ℕ) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin (tape k) → ZMod 2)).map
        (fun w => draw k (List.ofFn fun i => decide (w i = 1))) =
      ProbComp.eval (sampleZ (input k)) := by
  let e : (Fin (tape k) → ZMod 2) ≃ BitString (tape k) :=
    Equiv.arrowCongr (Equiv.refl _) bitEquiv
  rw [← draw_uniformList k (tape k) le_rfl, BitString.uniformList, PMF.map_comp]
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  rfl

end QromOT.BatchOT.FS.GaussianSampler
