module

public import EchoOT.NativeImplementationWireCopy

/-!
# Native classical setup for the wrapper's quantum activation

The preparation phase computes the exact shorter mailbox view, its pinned
input frame, and the associated one-hot selector. Its output is a contiguous
block of cleanly written native wires.
-/

public section

namespace EchoOT.NativeImplementation

open LocalUC Cslib.Quantum Turing.MultiTapeTM

variable {O : LocalUC.Oracle}

@[expose] def prepView (A : Controller O) (cap : ℕ → ℕ) (p : OracleInputSize × Word) : Word :=
  let n := p.1.securityParameter
  batchWord A cap n (recap (A.receive.eval n) p.2)

theorem prepView_polytime (A : Controller O) {cap : ℕ → ℕ}
    (capTime : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime (prepView A cap) (encPair encOracleInputSize encBits) encBits := by
  have n := encOracleInputSize_securityParameter_polyTime
    (ComputableInPolyTime.fst encOracleInputSize encBits)
  have r : ComputableInPolyTime A.receive.eval encUnary encUnary := by
    unfold Budget.eval
    fun_prop
  have view := recap_polytime (r.comp n) (ComputableInPolyTime.snd encOracleInputSize encBits)
  exact (batchWord_polytime A capTime).comp (n.prod view)

theorem prepView_real (A S : Controller O) (cap : ℕ → ℕ) (n : ℕ) (mail : Word)
    (h : A.receive.eval n ≤ S.receive.eval n) :
    prepView A cap (⟨n, (S.read n mail).length⟩, S.read n mail) =
      batchWord A cap n (A.read n mail) := by
  change batchWord A cap n (recap (A.receive.eval n) (S.read n mail)) = _
  rw [recap_controller A S n mail h]

abbrev BatchPreparation (A : Controller O) (cap : ℕ → ℕ) :=
  ClassicalBlock encOracleInputSize OracleInputSize.classicalInputLength
    (fun s => batchWidth A cap s.securityParameter) (prepView A cap)

/-- Generate an actual reversible circuit for preparation at every native
input size. Its contiguous extension gives the batch word in wire order. -/
theorem batchPreparation_exists (A : Controller O) {cap : ℕ → ℕ}
    (capTime : ComputableInPolyTime cap encUnary encUnary) :
    Nonempty (BatchPreparation A cap) :=
  classicalBlock_exists
    (encOracleInputSize_classicalInputLength_polyTime ComputableInPolyTime.id')
    ((batchWidth_polytime A capTime).comp
      (encOracleInputSize_securityParameter_polyTime ComputableInPolyTime.id'))
    (prepView_polytime A capTime)

theorem batchPreparation_real (A S : Controller O) {cap : ℕ → ℕ} (prepare : BatchPreparation A cap)
    (n : ℕ) (mail : Word) (h : A.receive.eval n ≤ S.receive.eval n) :
    let a : OracleInputSize := ⟨n,(S.read n mail).length⟩
    let input := S.read n mail
    let B := GateCode.classicalRun (prepare.contiguous a)
      (inputState (prepare.width a + batchWidth A cap n) input)
    ∀ j : Fin (batchWidth A cap n),
      readBit B (prepare.width a + j.val) = (batchWord A cap n (A.read n mail)).getD j.val false := by
  dsimp only
  intro j
  let input := S.read n mail
  let a : OracleInputSize := ⟨n,input.length⟩
  let bits : Fin a.classicalInputLength → Bool := fun i => input[i.val]
  have words : List.ofFn bits = input := List.ofFn_getElem
  have eq := prepare.contiguous_correct a bits j
  rw [words, prepView_real A S cap n mail h] at eq
  exact eq

end EchoOT.NativeImplementation
