import QromOT.Grouped.Certified.Reduces

/-! # W0: the constant-false dummy slot -/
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

/-- T0: the dummy slot. -/
theorem reduces_const (c : ∀ k, Context k) :
    Reduces (fun k => wordTest k (fun _ => PMF.pure false) (c k)) := by
  -- any strict-QPT word program will do: the constant game has advantage zero
  let prog (_ : ℕ) (z : List Bool) : Cslib.Probability.FunctionOracleComp (DeviceOperation ⊕ Empty) Bool :=
    DeviceProgram.requestBit (.inl .measure) z
  have hp : Cslib.Probability.IsOraclePPT encBool prog :=
    DeviceProgram.isOraclePPTOn_requestBit _ _ (ComputableInPolyTime.snd encUnary encBits)
  obtain ⟨p, h⟩ := exists_advised_output hp
  obtain ⟨law, heq⟩ := h QuantumAdvice.empty
  refine ⟨QuantumAdvice.empty, law, fun _ => [], 0, ⟨prog, p, hp, heq⟩, ?_, negligible_zero,
    fun k => ?_⟩
  · simpa using PolynomiallyBounded.const 0
  · have h0 : gaussianAdv k (wordTest k (fun _ => PMF.pure false) (c k)) = 0 := by
      unfold gaussianAdv wordTest
      simp only [PMF.bind_const, Game.advantage_self]
    rw [h0]
    exact zero_le

end QromOT.BatchOT.Grouped.Lattice.Certified
