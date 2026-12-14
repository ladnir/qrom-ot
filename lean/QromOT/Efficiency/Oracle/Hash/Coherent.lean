import QromOT.Efficiency.Oracle.Hash.Horner
import CslibFrontier.Computability.Circuit.Quantum.CleanXor.Uniform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

namespace QromOT.BatchOT.CertifiedHash
open Cslib Cslib.BinaryField
open Turing.MultiTapeTM ComputableInPolyTime

/-- Widths, the modulus word, and the live seed in high-to-low coefficient order. -/
abbrev QueryData := (ℕ × ℕ) × (List Bool × List (List Bool))

abbrev queryEncoding : QueryData ↪ List Bool :=
  encProd (encProd encUnary encUnary) (encProd encBits (encList encBits))

abbrev queryInput (p : QueryData) : ℕ := p.1.1
abbrev queryOutput (p : QueryData) : ℕ := p.1.2

/-- Word computation used by the clean XOR circuit. -/
def queryEval (p : QueryData × List Bool) : List Bool :=
  evalWithModulus p.1.2.1 p.2 p.1.2.2

def queryReply (p : QueryData) (x : BitString (queryInput p)) :
    BitString (queryOutput p) :=
  fun j => (queryEval (p, List.ofFn x)).getD j.val false

theorem polyTime_queryEval :
    ComputableInPolyTime queryEval (encProd queryEncoding encBits) encBits := by
  unfold queryEval
  exact polyTime_evalWithModulus (by polytime) (by polytime) (by polytime)

/-- One uniform generator computes, copies the answer by XOR, and uncomputes;
the CSLib coherence theorem applies with an arbitrary entangled reference. -/
theorem exists_cleanQuery :
    Nonempty (Quantum.CleanXor.Family queryEncoding queryInput queryOutput queryReply) :=
  Quantum.CleanXor.exists_family_getD
    (by unfold queryInput; polytime) (by unfold queryOutput; polytime) polyTime_queryEval

/-- The circuit parameter for a sampled seed in the explicit binary field. -/
noncomputable def seededQuery {w k : ℕ} (hw : w ≠ 0) (b : ℕ)
    (c : Fin k → BinaryField w) : QueryData :=
  ((w, b), (modulusBits w, (List.ofFn fun i => List.ofFn (equivBits hw (c i))).reverse))

/-- Length of the advice modulus and the serialized live seed. The coefficient
words contain exactly `k * w` random bits; framing overhead is deterministic. -/
theorem seededQuery_lengths {w k : ℕ} (hw : w ≠ 0) (b : ℕ)
    (c : Fin k → BinaryField w) :
    (seededQuery hw b c).2.1.length = w + 1 ∧
      (encList encBits (seededQuery hw b c).2.2).length = k * (2 * w + 1) := by
  constructor
  · exact length_modulusBits hw
  · simp only [seededQuery, length_encList_reverse]
    rw [length_encList_of_forall _ _ (k := w)]
    · simp
    · intro u hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      simp [encBits_apply]

/-- Pack all seed coordinates into one uniform tape, with each coefficient occupying
one consecutive field word. No rejection or variable-length sampling is used. -/
noncomputable def seedTape {w k : ℕ} (hw : w ≠ 0) :
    BitString (k * w) ≃ (Fin k → BinaryField w) where
  toFun tape i := (equivBits hw).symm fun j => tape (finProdFinEquiv (i, j))
  invFun c i :=
    let ij := finProdFinEquiv.symm i
    equivBits hw (c ij.1) ij.2
  left_inv tape := by
    funext i
    obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective i
    simp
  right_inv c := by
    funext i
    simp

theorem seedTape_uniform {w k : ℕ} (hw : w ≠ 0) :
    (Cslib.Probability.PMF.uniformOfFintype (BitString (k * w))).map (seedTape hw) =
      Cslib.Probability.PMF.uniformOfFintype (Fin k → BinaryField w) :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv _

/-- Prepare the seed parameter directly from sampled bits. The preparation performs
only indexing and framing, and never decodes a field element. -/
def tapedQuery {w k : ℕ} (g : List Bool) (b : ℕ)
    (tape : BitString (k * w)) : QueryData :=
  ((w, b), (g, (List.ofFn fun i : Fin k =>
    List.ofFn fun j : Fin w => tape (finProdFinEquiv (i, j))).reverse))

theorem tapedQuery_eq_seededQuery {w k : ℕ} (hw : w ≠ 0) (b : ℕ)
    (tape : BitString (k * w)) :
    tapedQuery (w := w) (k := k) (modulusBits w) b tape =
      seededQuery hw b (seedTape hw tape) := by
  simp [tapedQuery, seededQuery, seedTape]

/-- Sampling a binary tape and framing it produces exactly the same classical
parameters as sampling the polynomial coefficients independently in the field. -/
theorem tapedQuery_uniform {w k : ℕ} (hw : w ≠ 0) (b : ℕ) :
    (Cslib.Probability.PMF.uniformOfFintype (BitString (k * w))).map
        (tapedQuery (w := w) (k := k) (modulusBits w) b) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin k → BinaryField w)).map
        (seededQuery hw b) := by
  rw [← seedTape_uniform hw, PMF.map_comp]
  congr 1
  funext tape
  exact tapedQuery_eq_seededQuery hw b tape

/-- The arities, modulus and framed seed together have polynomial encoded length. -/
theorem seededQuery_encoding_length {w k : ℕ} (hw : w ≠ 0) (b : ℕ)
    (c : Fin k → BinaryField w) :
    (queryEncoding (seededQuery hw b c)).length = 6 * w + 2 * b + 6 + k * (2 * w + 1) := by
  have h := seededQuery_lengths hw b c
  simp only [queryEncoding, length_encProd, encUnary_apply, List.length_replicate,
    encBits_apply, h.1, h.2]
  change 2 * (2 * w + 1 + b) + 1 + (2 * (w + 1) + 1 + k * (2 * w + 1)) = _
  omega

/-- The same generator has polynomial scratch, total register and gate counts in
the encoded seeded query parameters. The polynomials are uniform in `w,b,k`. -/
theorem seededQuery_bounds
    (D : Quantum.CleanXor.Family queryEncoding queryInput queryOutput queryReply) :
    ∃ p q : Polynomial ℕ, ∀ {w k : ℕ} (hw : w ≠ 0) (b : ℕ)
      (c : Fin k → BinaryField w),
      w + D.work (seededQuery hw b c) + b ≤ p.eval (6 * w + 2 * b + 6 + k * (2 * w + 1)) ∧
      (D.gates (seededQuery hw b c)).length ≤ q.eval (6 * w + 2 * b + 6 + k * (2 * w + 1)) := by
  obtain ⟨p, q, h⟩ := D.bounds
  refine ⟨p, q, ?_⟩
  intro w k hw b c
  rw [← seededQuery_encoding_length hw b c]
  exact h (seededQuery hw b c)

/-- For every valid encoded address, the coherent circuit reply is exactly the
balanced binary digest of the same hash chosen for the seeded games. -/
theorem seededQuery_hash {X Y : Type} {a b w k : ℕ}
    (hw : w ≠ 0) (ha : a ≤ w) (hb : b ≤ w)
    (x : X ↪ BitString a) (y : BitString b ≃ Y)
    (c : Fin k → BinaryField w) (address : X) :
    y (queryReply (seededQuery hw b c)
      (fun i => if hi : i.val < a then x address ⟨i.val, hi⟩ else false)) =
      (binary hw ha hb x y).hash (fun _ => c) address :=
  (binary_hash_eq_modulus hw ha hb x y c address).symm

end QromOT.BatchOT.CertifiedHash
