module

public import EchoOT.PackedCodec
import all EchoOT.PackedCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import EchoOT.HonestSimulationDecisionCodecSize
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Canonical packed challenge at the ordinary LWE input port

The challenger supplies one matrix and one target vector. Residues use
binary least representatives. Rows and vectors use the existing framed
canonical packed formats.
-/

public section

namespace EchoOT.HonestSimulation.Decision.Packed

open PackedInstance PackedCodec LocalUC SenderLWE Turing.MultiTapeTM Cslib
attribute [local instance] Parameters.prime

variable (p : Parameters) (n : ℕ)

abbrev matrixFormat : Format (p.Matrix n) :=
  Format.vector (p.rows n) (Format.vector (p.dim n) (Format.residue (p.q n)))

abbrev keyFormat : Format (p.Keys n) :=
  Format.vector (p.rows n) (Format.residue (p.q n))

abbrev challengeFormat : Format (Challenge (p.q n) (p.rows n) (p.dim n)) :=
  Format.pair (matrixFormat p n) (keyFormat p n)

/-- A single public encoder for both challenge distributions. -/
abbrev challengeCode : Challenge (p.q n) (p.rows n) (p.dim n) ↪ Word :=
  (challengeFormat p n).enc

@[expose] def challengeLength : ℕ :=
  2 * (p.rows n * (2 * (p.dim n * (2 * (p.q n).size + 1)) + 1)) + 1 +
    p.rows n * (2 * (p.q n).size + 1)

private theorem vector_len {X : Type} (k : ℕ) (F : Format X) (v : Fin k → X)
    {b : ℕ} (bound : ∀ x, (F.enc x).length ≤ b) :
    ((Format.vector k F).enc v).length ≤ k * (2*b+1) := by
  change (encList F.enc (List.ofFn v)).length ≤ _
  simpa only [List.length_ofFn] using length_encList_le F.enc (List.ofFn v) (fun x _ => bound x)

private theorem residue_len (x : ZMod (p.q n)) :
    ((Format.residue (p.q n)).enc x).length ≤ (p.q n).size :=
  length_encNat_le_of_lt_two_pow (x.val_lt.trans (Nat.lt_size_self (p.q n)))

theorem challengeCode_within (c : Challenge (p.q n) (p.rows n) (p.dim n)) :
    (challengeCode p n c).length ≤ challengeLength p n := by
  rcases c with ⟨A,k⟩
  have matrix := vector_len (p.rows n) (Format.vector (p.dim n) (Format.residue (p.q n))) A
    (fun v => vector_len (p.dim n) _ v (residue_len p n))
  have key := vector_len (p.rows n) (Format.residue (p.q n)) k (residue_len p n)
  change (encPair (matrixFormat p n).enc (keyFormat p n).enc (A,k)).length ≤ _
  simp only [encPair_apply, List.length_append, length_frame, challengeLength]
  exact add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 matrix) 1) key


theorem matrixCode_within_challengeLength (A : p.Matrix n) :
    ((matrixFormat p n).enc A).length ≤ challengeLength p n := by
  have fit := challengeCode_within p n (A,0)
  change (encPair (matrixFormat p n).enc (keyFormat p n).enc (A,0)).length ≤ _ at fit
  simp only [encPair_apply, List.length_append, length_frame] at fit
  omega


omit n in
theorem challengeLength_polytime
    (rows : ComputableInPolyTime p.rows encUnary encUnary)
    (dim : ComputableInPolyTime p.dim encUnary encUnary)
    (modulusBits : ComputableInPolyTime (fun n => (p.q n).size) encUnary encUnary) :
    ComputableInPolyTime (challengeLength p) encUnary encUnary := by
  have one : ComputableInPolyTime (fun _ : ℕ => 1) encUnary encUnary := .const 1
  have two : ComputableInPolyTime (fun _ : ℕ => 2) encUnary encUnary := .const 2
  let frameTime {f : ℕ → ℕ} (t : ComputableInPolyTime f encUnary encUnary) :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' two t) one
  have coordinate := frameTime modulusBits
  have row := frameTime (ComputableInPolyTime.unary_mul' dim coordinate)
  have matrix := frameTime (ComputableInPolyTime.unary_mul' rows row)
  exact ComputableInPolyTime.unary_add' matrix (ComputableInPolyTime.unary_mul' rows coordinate)

end EchoOT.HonestSimulation.Decision.Packed
