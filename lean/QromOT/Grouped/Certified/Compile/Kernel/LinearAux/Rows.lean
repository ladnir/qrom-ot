import QromOT.Grouped.Certified.Compile.Kernel.LinearAux.Label
import QromOT.Grouped.Certified.Codes.AddressInput
import QromOT.Regev.Encoding.Crypto

/-! # X1k2 (part 3): check columns, output rows and the correction

The label vectors `x : (batch k).Row → (batch k).L` use `labelsCode k`, the `rawRows k` label
blocks in row order (the code of `Sender.base` in `Sample.sendCode`). Indices are unary naturals.

* `colBit k A j i`: the bit `(batch k).column A j i = A j (Check.ix _ _ i)`, read at position
  `j * Check.size (rawRows k) (count k) + i` of the check answer word `answerCode k .check`
  (`colBit_exact`).
* `outBit k M j i`: the bit `(batch k).outRow M j i` of `Matrix.family (n k) (n k)` at the
  basis vector of `split k i`: `j == i` for `i < n k`, else bit `j * n k + (i - n k)` of the seed
  word `gridCode (n k) (n k)` (`outBit_exact`). It is the binary `Coeff.outputBit` with batch
  function `id` evaluated at `n k`, so the binary `Coeff.outputBit_at` applies verbatim.
* `colMixWord`, `outMixWord`: `mix (P.column A j) x`, `mix (P.outRow M j) x` (`*_exact`).
* `correctWord`: the round-3 message `correct r σ x` in `flight5 (batch k) (fields k)`
  (`correctWord_exact`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.LinearWord

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape FS.Growing FS.Asym.Narrow.BinaryWords
open QromOT.BatchOT.Global
open CertifiedNetworkPorts (word)
open CertifiedPartyUniform (word_prod)
open CertifiedNetworkCodecs (choice flight5)
open RegevField (emit emit_ppt emit_word)
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit bitBranch bitBranch_branchBit)

/-- A label vector: `rawRows k` label blocks in row order. -/
abbrev labelsCode (k : ℕ) : BitCode ((batch k).Row → (batch k).L) :=
  (bitsCode (label k)).pi (rawRows k)

variable {I : Type} {e : I ↪ List Bool}

/-! ## Coefficient bits -/

/-- Bit `i` of check column `j` in the check answer word `A`. -/
def colBit (k : ℕ) (A : List Bool) (j i : ℕ) : Bool :=
  Coeff.checkBit (fun k => Check.size (rawRows k) (count k)) (k, A, j, i)

theorem colBit_ppt {k j i : I → ℕ} {A : I → List Bool} (hk : ComputableInPolyTime k e encUnary)
    (hA : ComputableInPolyTime A e encBits) (hj : ComputableInPolyTime j e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => colBit (k x) (A x) (j x) (i x)) e encBool :=
  (Coeff.checkBit_ppt checkSize_ppt).comp (hk.prod (hA.prod (hj.prod hi)))

theorem colBit_exact (k : ℕ) (A : (batch k).CheckVal) (j : (batch k).Check) (i : (batch k).Row) :
    colBit k (word (answerCode k .check) A) j.val i.val = branchBit ((batch k).column A j i) := by
  change (List.ofFn ((gridCode (count k) (Check.size (rawRows k) (count k))).enc A)).getD
      (j.val * Check.size (rawRows k) (count k) + (Check.ix (rawRows k) (count k) i).val) false =
    branchBit (A j (Check.ix _ _ i))
  rw [Coeff.gridWord]
  exact Coeff.matrixWord_at A j _

/-- Bit `i` of output row `j` in the output-seed word `M`. -/
def outBit (k : ℕ) (M : List Bool) (j i : ℕ) : Bool :=
  Coeff.outputBit (fun m => m) (n k, M, j, i)

theorem outBit_ppt {k j i : I → ℕ} {M : I → List Bool} (hk : ComputableInPolyTime k e encUnary)
    (hM : ComputableInPolyTime M e encBits) (hj : ComputableInPolyTime j e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => outBit (k x) (M x) (j x) (i x)) e encBool :=
  (Coeff.outputBit_ppt (batch := fun m => m) id').comp
    ((n_ppt.comp hk).prod (hM.prod (hj.prod hi)))

theorem outBit_exact (k : ℕ) (M : (batch k).OutSeed) (j : Fin (batch k).n) (i : (batch k).Row) :
    outBit k (word (gridCode (n k) (n k)) M) j.val i.val = branchBit ((batch k).outRow M j i) := by
  change Coeff.outputBit (fun m => m)
    (n k, List.ofFn ((gridCode (n k) (n k)).enc M), j.val, i.val) = _
  rw [Coeff.gridWord]
  exact Coeff.outputBit_at (fun m => m) (n k) M j i

/-! ## Combined labels -/

/-- `mix (P.column A j) x`. -/
def colMixWord (k : ℕ) (A : List Bool) (j : ℕ) (xs : List Bool) : List Bool :=
  mixBy (rawRows k) (label k) (fun i => colBit k A j i) xs

theorem colMixWord_ppt {k j : I → ℕ} {A xs : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hA : ComputableInPolyTime A e encBits)
    (hj : ComputableInPolyTime j e encUnary) (hxs : ComputableInPolyTime xs e encBits) :
    ComputableInPolyTime (fun x => colMixWord (k x) (A x) (j x) (xs x)) e encBits := by
  have p := fst e encUnary
  exact mixBy_ppt (rawRows_ppt.comp hk) (label_ppt.comp hk)
    (colBit_ppt (hk.comp p) (hA.comp p) (hj.comp p) (snd e encUnary)) hxs

theorem colMixWord_exact (k : ℕ) (A : (batch k).CheckVal) (j : (batch k).Check)
    (x : (batch k).Row → (batch k).L) :
    colMixWord k (word (answerCode k .check) A) j.val (word (labelsCode k) x) =
      word (batch k).labCode (mix ((batch k).column A j) x) :=
  mixBy_exact (m := rawRows k) (d := label k) _ x _ (colBit_exact k A j)

/-- `mix (P.outRow M j) x`. -/
def outMixWord (k : ℕ) (M : List Bool) (j : ℕ) (xs : List Bool) : List Bool :=
  mixBy (rawRows k) (label k) (fun i => outBit k M j i) xs

theorem outMixWord_ppt {k j : I → ℕ} {M xs : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hM : ComputableInPolyTime M e encBits)
    (hj : ComputableInPolyTime j e encUnary) (hxs : ComputableInPolyTime xs e encBits) :
    ComputableInPolyTime (fun x => outMixWord (k x) (M x) (j x) (xs x)) e encBits := by
  have p := fst e encUnary
  exact mixBy_ppt (rawRows_ppt.comp hk) (label_ppt.comp hk)
    (outBit_ppt (hk.comp p) (hM.comp p) (hj.comp p) (snd e encUnary)) hxs

theorem outMixWord_exact (k : ℕ) (M : (batch k).OutSeed) (j : Fin (batch k).n)
    (x : (batch k).Row → (batch k).L) :
    outMixWord k (word (gridCode (n k) (n k)) M) j.val (word (labelsCode k) x) =
      word (batch k).labCode (mix ((batch k).outRow M j) x) :=
  mixBy_exact (m := rawRows k) (d := label k) _ x _ (outBit_exact k M j)

/-! ## The correction -/

/-- `correct r σ x = (r.matrix, fun j => σ j + π (mix (P.outRow r.matrix j) x))`, from the
output-seed word `M`, the choice word `σ` and the label vector word `xs`. -/
def correctWord (k : ℕ) (M σ xs : List Bool) : List Bool :=
  M ++ emit (n k) (fun j => Bool.xor (σ.getD j false) (piBit (outMixWord k M j xs)))

theorem correctWord_ppt {k : I → ℕ} {M σ xs : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hM : ComputableInPolyTime M e encBits)
    (hσ : ComputableInPolyTime σ e encBits) (hxs : ComputableInPolyTime xs e encBits) :
    ComputableInPolyTime (fun x => correctWord (k x) (M x) (σ x) (xs x)) e encBits := by
  have p := fst e encUnary
  have j := snd e encUnary
  exact bitsAppend hM (emit_ppt (n_ppt.comp hk) (bool_xor.comp
    ((bitsGetDWithInput (hσ.comp p) j false).prod
      (piBit_ppt (outMixWord_ppt (hk.comp p) (hM.comp p) j (hxs.comp p))))))

theorem choice_getD (k : ℕ) (σ : (batch k).Choice) (j : Fin (batch k).n) :
    (word (choice (batch k)) σ).getD j.val false = branchBit (σ j) := by
  change (word (bitsCode (n k)) σ).getD j.val false = _
  rw [word_bits, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt),
    List.getElem_ofFn]
  rfl

theorem correctWord_exact (k : ℕ) (r : (shape k).Receiver) (σ : (batch k).Choice)
    (x : (batch k).Row → (batch k).L) :
    correctWord k (word (gridCode (n k) (n k)) r.matrix) (word (choice (batch k)) σ)
        (word (labelsCode k) x) =
      word (flight5 (batch k) (Wire.fields k)) (correct r σ x) := by
  rw [word_prod, correctWord, emit_word]
  congr 1
  change word (bitsCode (n k)) _ = word (bitsCode (n k)) _
  congr 1
  funext j
  rw [choice_getD, outMixWord_exact, piBit_exact, ← branch_add, bitBranch_branchBit]
  rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay.LinearWord
