import QromOT.Grouped.LatticeCharge

/-! # The computational obligation for one column

The equality below is an implementation obligation for the exact game,
including its auxiliary input and initial state. No oracle or test class
is added to the lattice assumption. -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice
open Cslib Cslib.Crypto QromOT.BatchOTq
open FS.Growing FS.Growing.Regev
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open Shape Shape.Switch Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Turing.MultiTapeTM
open scoped NNReal

/-- The context has a polynomial-size binary representation. Even the row
overwritten by the challenge may be kept as a redundant slot. -/
def contextSize (k : ℕ) := n k + n k * (aSize k + keySize k)

theorem context_polynomial : PolynomiallyBounded contextSize := by
  have hn := n_ppt.polynomiallyBounded
  have ha := aSize_ppt.polynomiallyBounded
  have hb := keySize_ppt.polynomiallyBounded
  unfold contextSize
  fun_prop

theorem context_bits (k : ℕ) : Fintype.card (Context k) ≤ 2 ^ contextSize k := by
  simp only [Context,ColumnRows,RowPair,Bits,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,ZMod.card,contextSize]
  rw [pow_add (2:ℕ) (n k),Nat.mul_comm (n k) (aSize k + keySize k),pow_mul,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)

/-- This is the remaining QPT proof obligation on a family of word tests.
The classical advice, quantum advice and uniform program are fixed before
the sample is drawn. -/
def Implemented (g : ℕ → List Bool → Game) : Prop :=
  ∃ (a : QuantumAdvice) (T : ℕ → List Bool → Game) (z : ℕ → List Bool),
    IsQPTWithAdvice a encBool T ∧ PolynomiallyBounded (fun k => (z k).length) ∧
    ∀ k x, g k x = T k (encProd encBits encBits (z k,x))

theorem charge_negligible
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise)
    (f : ∀ k, Test (shape k))
    (h : Implemented (fun k => wordTest k (f k) (context k (f k)))) :
    Negligible (fun k => (charge k (f k)).toNNReal) := by
  obtain ⟨a,T,z,hT,hz,hg⟩ := h
  have hsmall : Negligible (fun k => gaussianAdv k (wordTest k (f k) (context k (f k)))) := by
    simp only [show ∀ k, wordTest k (f k) (context k (f k)) =
      fun x => T k (encProd encBits encBits (z k,x)) from fun k => funext (hg k)]
    exact hard a T hT z hz
  have hs : Negligible sampling :=
    FS.GaussianSampler.negligible_error.polynomiallyBounded_mul samples_ppt.polynomiallyBounded
  apply negligible_of_le ((hs.add_fun hsmall).polynomiallyBounded_mul n_ppt.polynomiallyBounded)
  intro k
  apply Real.toNNReal_le_iff_le_coe.mpr
  simp only [charge,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_add,le_refl]

end QromOT.BatchOT.Grouped.Lattice
