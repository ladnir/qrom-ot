import QromOT.Efficiency.Cost.BoolCost.Codec
import CslibFrontier.Computability.Circuit.Boolean.Word

/-! # `BoolCost` of word comparisons and selection

Bridges from cslib-frontier's `Computability/Circuit/Boolean/Word.lean` (and the Boolean
synthesis rules) to `BoolCost`, for address validity, equality tests and selection in the
seeded hash backends. Words are read in binary, least significant bit first (`bitsVal`).

* `ltConst_boolCost`: `bitsVal x < N` for a fixed `N`, `5 w + 4` (any `N`).
* `lt_boolCost`: `bitsVal x < bitsVal y` for two words in memory, `5 w + 2`.
* `eqConst_boolCost`: `x = v` for a fixed `v`, `2 w + 1`.
* `eq_boolCost`: equality of two words in memory, `6 w + 1`.
* `mux_boolCost`: a memory bit selects one of two words in memory, `4 w`.
-/

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Circuits Cslib.Circuits.Boolean

variable {w : ℕ}

/-- Range comparison with a fixed bound: `bitsVal x < N` costs `5 w + 4`. -/
theorem ltConst_boolCost (N : ℕ) :
    BoolCost (fun x : Bits w => fun _ : Fin 1 => decide (bitsVal x < N)) (5 * w + 4) := by
  by_cases hN : N < 2 ^ w
  · -- the two constants make the bound word available; then cslib's comparator
    let s := inputs w ∪ ({fun _ => true} ∪ {fun _ => false})
    have hc : Synthesis interpretation (inputs w) ({fun _ => true} ∪ {fun _ => false}) 2 :=
      (Synthesis.const true).union (Synthesis.const false)
    have hult := Synthesis.word_ult (s := s) (fun x : Bits w => BitString.equivBitVec x)
      (fun _ => BitVec.ofNat w N)
      (fun i => Or.inl ⟨i, funext fun x => (BitString.getLsbD_equivBitVec x i).symm⟩)
      (fun i => by
        cases h : (BitVec.ofNat w N).getLsbD i.val
        · exact Or.inr (Or.inr (Set.mem_singleton_iff.2 rfl))
        · exact Or.inr (Or.inl (Set.mem_singleton_iff.2 rfl)))
    refine BoolCost.of_synthesis ((hc.trans hult).mono Set.Subset.rfl ?_ (by omega))
    rintro _ ⟨j, rfl⟩
    refine Set.mem_singleton_iff.2 (funext fun x => ?_)
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN, bitsVal]
    exact decide_eq_decide.2 Iff.rfl
  · refine ((BoolCost.const (a := w) fun _ : Fin 1 => true).congr fun x => ?_).mono (by omega)
    funext _
    have := bitsVal_lt x
    exact (decide_eq_true (by omega)).symm

/-- Comparison of two words in memory: `bitsVal (left) < bitsVal (right)` costs `5 w + 2`
(cslib's `word_ult`). -/
theorem lt_boolCost :
    BoolCost (fun x : Bits (w + w) => fun _ : Fin 1 =>
      decide (bitsVal (leftBits x) < bitsVal (rightBits x))) (5 * w + 2) := by
  have h := Synthesis.word_ult (s := inputs (w + w))
    (fun x : Bits (w + w) => BitString.equivBitVec (leftBits x))
    (fun x : Bits (w + w) => BitString.equivBitVec (rightBits x))
    (fun i => ⟨Fin.castAdd w i, funext fun x =>
      (BitString.getLsbD_equivBitVec (leftBits x) i).symm⟩)
    (fun i => ⟨Fin.natAdd w i, funext fun x =>
      (BitString.getLsbD_equivBitVec (rightBits x) i).symm⟩)
  refine BoolCost.of_synthesis (h.mono Set.Subset.rfl ?_ le_rfl)
  rintro _ ⟨j, rfl⟩
  refine Set.mem_singleton_iff.2 (funext fun x => ?_)
  simp only [BitVec.ult, bitsVal]
  exact decide_eq_decide.2 Iff.rfl

/-- Equality with a fixed word: `2 w + 1`. -/
theorem eqConst_boolCost (v : Bits w) :
    BoolCost (fun x : Bits w => fun _ : Fin 1 => decide (x = v)) (2 * w + 1) := by
  have h := Synthesis.word_eq_const (s := inputs w) (fun x : Bits w => BitString.equivBitVec x)
    (fun i => ⟨i, funext fun x => (BitString.getLsbD_equivBitVec x i).symm⟩) (BitString.equivBitVec v)
  refine BoolCost.of_synthesis (h.mono Set.Subset.rfl ?_ le_rfl)
  rintro _ ⟨j, rfl⟩
  refine Set.mem_singleton_iff.2 (funext fun x => ?_)
  simp

/-- Equality of the two halves of memory: `6 w + 1` (one exclusive nor per bit and a
conjunction). -/
theorem eq_boolCost :
    BoolCost (fun x : Bits (w + w) => fun _ : Fin 1 => decide (leftBits x = rightBits x))
      (6 * w + 1) := by
  have h := Synthesis.forall_mem (s := inputs (w + w)) Finset.univ
    (fun i (x : Bits (w + w)) => !(leftBits x i ^^ rightBits x i)) (fun _ => 5) fun i _ =>
      ((Synthesis.of_mem (s := inputs (w + w)) (f := fun x => leftBits x i)
        ⟨Fin.castAdd w i, rfl⟩).xor (Synthesis.of_mem (s := inputs (w + w))
          (f := fun x => rightBits x i) ⟨Fin.natAdd w i, rfl⟩)).not
  refine BoolCost.of_synthesis (h.mono Set.Subset.rfl ?_ (by simp; omega))
  rintro _ ⟨j, rfl⟩
  refine Set.mem_singleton_iff.2 (funext fun x => ?_)
  simp only [Finset.mem_univ, forall_const]
  refine decide_eq_decide.2 ⟨fun h i => by rw [h]; simp, fun h => funext fun i => ?_⟩
  have := h i
  revert this
  cases leftBits x i <;> cases rightBits x i <;> simp

/-- A memory bit (first) selects one of two words (then): `4 w`. -/
theorem mux_boolCost :
    BoolCost (fun x : Bits (1 + (w + w)) =>
      if x (Fin.castAdd (w + w) 0) then leftBits (rightBits x) else rightBits (rightBits x))
      (4 * w) := by
  have h := BoolCost.ite (b := w)
    (BoolCost.wiring (a := 1 + (w + w)) (fun _ : Fin 1 => Fin.castAdd (w + w) 0))
    ((BoolCost.leftBits (a := w) (b := w)).comp (BoolCost.rightBits (a := 1)))
    ((BoolCost.rightBits (a := w) (b := w)).comp (BoolCost.rightBits (a := 1)))
  simpa using h

end Cslib.Crypto.Protocols.UC.Quantum
