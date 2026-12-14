import QromOT.Efficiency.Oracle.Hash.Coherent

namespace QromOT.BatchOT.CertifiedHash
open Cslib Cslib.BinaryField

/-- Use the address codec's width directly. Field multiplication already interprets
short coordinate words with missing coordinates equal to zero. -/
noncomputable def addressQuery {w k : ℕ} (hw : w ≠ 0) (a b : ℕ)
    (c : Fin k → BinaryField w) : QueryData :=
  ((a, b), (seededQuery hw b c).2)

private theorem fieldOfAddress {a w : ℕ} (hw : w ≠ 0) (ha : a ≤ w)
    (word : BitString a) :
    fieldOfBits (basis hw) (List.ofFn word) = BinaryField.embed hw ha word := by
  rw [fieldOfBits_basis, BinaryField.embed_apply]
  congr 1
  funext j
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split <;> rfl

/-- Run the polynomial hash directly on the address wires, without padding wires. -/
theorem addressQuery_hash {X Y : Type} {a b w k : ℕ}
    (hw : w ≠ 0) (ha : a ≤ w) (hb : b ≤ w)
    (x : X ↪ BitString a) (y : BitString b ≃ Y)
    (c : Fin k → BinaryField w) (address : X) :
    y (queryReply (addressQuery hw a b c) (x address)) =
      (binary hw ha hb x y).hash (fun _ => c) address := by
  let coeffs := fun i => List.ofFn (equivBits hw (c i))
  have ht := isMulTable_fieldTable hw
  have heval : fieldOfBits (basis hw)
      (evalWord (fieldTable w) (List.ofFn (x address)) (List.ofFn coeffs).reverse) =
        Probability.polynomialHash c (BinaryField.embed hw ha (x address)) := by
    rw [evalWord_eq_hornerBits, ht.1, fieldOfBits_hornerBits _ (fieldOfBits_fieldMul ht),
      fieldOfAddress hw ha]
    simp only [coeffs, fieldOfBits_ofFn, AddEquiv.symm_apply_apply, Probability.polynomialHash]
  unfold FS.Seeded.PolyHash.hash
  change y (fun j => (evalWord (fieldTable w) (List.ofFn (x address))
    (List.ofFn coeffs).reverse).getD j false) = y (fun j => equivBits hw
      (Probability.polynomialHash c (BinaryField.embed hw ha (x address))) (Fin.castLE hb j))
  rw [← heval]
  congr 1
  funext j
  rw [equivBits_fieldOfBits]
  rfl

open Turing.MultiTapeTM

theorem addressQuery_encoding_length {w k : ℕ} (hw : w ≠ 0) (a b : ℕ)
    (c : Fin k → BinaryField w) :
    (queryEncoding (addressQuery hw a b c)).length =
      4 * a + 2 * w + 2 * b + 6 + k * (2 * w + 1) := by
  have h := seededQuery_lengths hw b c
  simp only [queryEncoding, length_encProd, encUnary_apply, List.length_replicate,
    encBits_apply, addressQuery, h.1, h.2]
  change 2 * (2 * a + 1 + b) + 1 + (2 * (w + 1) + 1 + k * (2 * w + 1)) = _
  omega

/-- A single pair of polynomials bounds the register width and gate count for all
valid address, modulus, and seed widths. -/
theorem addressQuery_bounds
    (D : Quantum.CleanXor.Family queryEncoding queryInput queryOutput queryReply) :
    ∃ p q : Polynomial ℕ, ∀ {w k : ℕ} (hw : w ≠ 0) (a b : ℕ)
      (c : Fin k → BinaryField w),
      let L := 4 * a + 2 * w + 2 * b + 6 + k * (2 * w + 1)
      a + D.work (addressQuery hw a b c) + b ≤ p.eval L ∧
        (D.gates (addressQuery hw a b c)).length ≤ q.eval L := by
  obtain ⟨p, q, h⟩ := D.bounds
  refine ⟨p, q, ?_⟩
  intro w k hw a b c
  dsimp
  rw [← addressQuery_encoding_length hw a b c]
  exact h (addressQuery hw a b c)

end QromOT.BatchOT.CertifiedHash
