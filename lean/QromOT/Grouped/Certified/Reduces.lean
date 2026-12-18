import QromOT.Grouped
import QromOT.Efficiency.Execution.FixTape

/-! # `Reduces`: advantage domination by a QPT word test with advice -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Inside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (Request held)
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev
open scoped Classical NNReal
open Turing.MultiTapeTM
/-- advantage-dominating replacement for `Implemented` -/
def Reduces (g : ℕ → List Bool → Game) : Prop :=
  ∃ (a : QuantumAdvice) (T : ℕ → List Bool → Game) (z : ℕ → List Bool) (ε : ℕ → NNReal),
    IsQPTWithAdvice a encBool T ∧ PolynomiallyBounded (fun k => (z k).length) ∧ Negligible ε ∧
    ∀ k, gaussianAdv k (g k) ≤ gaussianAdv k (fun x => T k (encProd encBits encBits (z k,x))) + ε k

theorem Implemented.reduces {g} (h : Implemented g) : Reduces g := by
  obtain ⟨a,T,z,hT,hz,hg⟩ := h
  refine ⟨a,T,z,0,hT,hz,negligible_zero,fun k => ?_⟩
  simp only [show g k = fun x => T k (encProd encBits encBits (z k,x)) from funext (hg k)]
  simp

theorem charge_negligible'
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise)
    (f : ∀ k, Switch.Test (shape k))
    (h : Reduces (fun k => wordTest k (f k) (context k (f k)))) :
    Negligible (fun k => (charge k (f k)).toNNReal) := by
  obtain ⟨a,T,z,ε,hT,hz,hε,hg⟩ := h
  have hsmall : Negligible (fun k => gaussianAdv k (wordTest k (f k) (context k (f k)))) :=
    negligible_of_le ((hard a T hT z hz).add hε) hg
  have hs : Negligible sampling :=
    FS.GaussianSampler.negligible_error.polynomiallyBounded_mul samples_ppt.polynomiallyBounded
  apply negligible_of_le ((hs.add_fun hsmall).polynomiallyBounded_mul n_ppt.polynomiallyBounded)
  intro k
  apply Real.toNNReal_le_iff_le_coe.mpr
  simp only [charge,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_add,le_refl]

/-- Tape mixtures: binary-style derandomization. -/
theorem Reduces.of_mixture {g : ℕ → List Bool → Game}
    {R : ℕ → Type} [∀ k, Finite (R k)] (tape : ∀ k, PMF (R k))
    (word : ∀ k, R k → List Bool) {size : ℕ → ℕ} (hsize : PolynomiallyBounded size)
    (hword : ∀ k r, (word k r).length ≤ size k)
    (a : QuantumAdvice) (T : ℕ → List Bool → Game) (hT : IsQPTWithAdvice a encBool T)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (ε : ℕ → NNReal) (hε : Negligible ε)
    (approx : ∀ k x, Game.advantage (g k x) ((tape k).bind fun r =>
      T k (encProd encBits encBits (encProd encBits encBits (word k r, z k), x))) ≤ ε k) :
    Reduces g := by
  choose r hr using fun k => QromOT.BatchOT.Global.CertifiedSender.fix_tape
    (LWE.realEnsemble n samples width gaussianNoise k) (LWE.uniformEnsemble n samples width k)
    (tape k) (g k)
    (fun r x => T k (encProd encBits encBits (encProd encBits encBits (word k r, z k), x)))
    (ε k) (approx k)
  refine ⟨a, T, fun k => encProd encBits encBits (word k (r k), z k), fun k => ε k + ε k, hT, ?_,
    hε.add hε, fun k => ?_⟩
  · simp only [length_encProd, encBits_apply]
    have hw : PolynomiallyBounded (fun k => (word k (r k)).length) :=
      hsize.mono (Filter.Eventually.of_forall (fun k => hword k (r k)))
    exact (((PolynomiallyBounded.const 2).mul hw).add (PolynomiallyBounded.const 1)).add hz
  · have h := hr k
    unfold gaussianAdv
    rw [add_assoc] at h
    exact h
end QromOT.BatchOT.Grouped.Lattice.Certified
