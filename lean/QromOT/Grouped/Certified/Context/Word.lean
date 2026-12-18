import QromOT.Grouped.LatticeAdvice

/-! # W5: explicit word codes for one column challenge and its row context

A row pair `(A, b) : RowPair k` is written as the bits of the matrix part followed by the bits of
the key part, `rowWord k (A, b) = raw A ++ raw b`, a word of exactly `rowSize k` bits.

* `challengeWord k C` concatenates the `n k` row words of the challenge `C`, in group order.
* `contextWord k c` is the index `c.1` in unary (`c.1` ones then `n k - c.1` zeros, `n k` bits),
  followed by `challengeWord k (assemble k c.2)`. Its length is exactly `contextSize k`.

Both codes are injective. The lookups `contextIndex` and `contextRow` recover the index and a
row word from a context word; they are total on all words. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing FS.Growing.Regev
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit bitBranch branchBit_bitBranch
  bitBranch_branchBit)
open Cslib.BitString (listRow listRow_flatten_ofFn getD_listRow)

variable (k : ℕ)

/-! ### Bit words of fixed-width bit vectors -/

theorem raw_eq {m : ℕ} (x : Bits m) : Kernel.raw x = List.ofFn (fun i => branchBit (x i)) :=
  FS.Asym.Narrow.BinaryWords.code_bits x

@[simp] theorem length_raw {m : ℕ} (x : Bits m) : (Kernel.raw x).length = m := by
  rw [raw_eq, List.length_ofFn]

theorem branchBit_injective : Function.Injective branchBit := fun a b h => by
  rw [← bitBranch_branchBit a, h, bitBranch_branchBit]

theorem raw_injective (m : ℕ) : Function.Injective (Kernel.raw (m := m)) := fun x y h => by
  rw [raw_eq, raw_eq] at h
  funext i
  exact branchBit_injective (congrFun (List.ofFn_injective h) i)

theorem getD_raw {m : ℕ} (x : Bits m) (i : Fin m) :
    (Kernel.raw x).getD i.val false = branchBit (x i) := by
  rw [raw_eq, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

/-! ### Rows -/

/-- Width of one row word: the matrix part followed by the key part. -/
def rowSize := aSize k + keySize k

def rowWord (p : RowPair k) : List Bool := Kernel.raw p.1 ++ Kernel.raw p.2

@[simp] theorem length_rowWord (p : RowPair k) : (rowWord k p).length = rowSize k := by
  simp [rowWord, rowSize]

theorem rowWord_injective : Function.Injective (rowWord k) := fun p q h => by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact Prod.ext (raw_injective _ h1) (raw_injective _ h2)

/-! ### Challenge words -/

/-- Width of a challenge word. -/
def challengeSize := n k * rowSize k

/-- The rows of a challenge, in group order. -/
def challengeRows (C : Switch.Challenge (shape k)) : Fin (n k) → List Bool :=
  fun i => rowWord k (C.1 i, C.2 i)

def challengeWord (C : Switch.Challenge (shape k)) : List Bool :=
  (List.ofFn (challengeRows k C)).flatten

@[simp] theorem length_challengeWord (C : Switch.Challenge (shape k)) :
    (challengeWord k C).length = challengeSize k := by
  simp [challengeWord, challengeRows, challengeSize, List.sum_ofFn, n]
  ring

theorem listRow_challengeWord (C : Switch.Challenge (shape k)) (i : Fin (n k)) :
    listRow (rowSize k) i (challengeWord k C) = rowWord k (C.1 i, C.2 i) :=
  listRow_flatten_ofFn _ (fun _ => length_rowWord k _) i

theorem challengeWord_injective : Function.Injective (challengeWord k) := fun C D h => by
  have h' (i : Fin (n k)) := (listRow_challengeWord k C i).symm.trans
    ((congrArg (listRow (rowSize k) i) h).trans (listRow_challengeWord k D i))
  have e (i : Fin (n k)) := Prod.ext_iff.mp (rowWord_injective k (h' i))
  exact Prod.ext (funext fun i => (e i).1) (funext fun i => (e i).2)

theorem challengeWord_assemble (r : ColumnRows k) :
    challengeWord k (assemble k r) = (List.ofFn fun i => rowWord k (r i)).flatten := rfl

/-- A total decoder, left inverse to `challengeWord`. -/
def challengeOf (w : List Bool) : Switch.Challenge (shape k) :=
  (fun (i : Fin (n k)) j => bitBranch ((listRow (rowSize k) i w).getD j false),
   fun (i : Fin (n k)) j => bitBranch ((listRow (rowSize k) i w).getD (aSize k + j) false))

theorem challengeOf_challengeWord (C : Switch.Challenge (shape k)) :
    challengeOf k (challengeWord k C) = C := by
  refine Prod.ext (funext fun (i : Fin (n k)) => funext fun j => ?_)
    (funext fun (i : Fin (n k)) => funext fun j => ?_)
  · change bitBranch ((listRow (rowSize k) i (challengeWord k C)).getD j false) = C.1 i j
    rw [listRow_challengeWord, rowWord, List.getD_append _ _ _ _ (by simp), getD_raw,
      bitBranch_branchBit]
  · change bitBranch ((listRow (rowSize k) i (challengeWord k C)).getD (aSize k + j) false) =
      C.2 i j
    rw [listRow_challengeWord, rowWord, List.getD_append_right _ _ _ _ (by simp)]
    simp only [length_raw, Nat.add_sub_cancel_left]
    rw [getD_raw, bitBranch_branchBit]

theorem challenge_polynomial : PolynomiallyBounded challengeSize := by
  have hn := n_ppt.polynomiallyBounded
  have ha := aSize_ppt.polynomiallyBounded
  have hb := keySize_ppt.polynomiallyBounded
  unfold challengeSize rowSize
  fun_prop

/-! ### Context words -/

/-- The index `i < m` in unary over exactly `m` bits. -/
def indexWord (m i : ℕ) : List Bool := List.replicate i true ++ List.replicate (m - i) false

def contextWord (c : Context k) : List Bool :=
  indexWord (n k) c.1 ++ challengeWord k (assemble k c.2)

theorem contextSize_eq : contextSize k = n k + challengeSize k := rfl

@[simp] theorem length_contextWord (c : Context k) :
    (contextWord k c).length = contextSize k := by
  have := c.1.isLt
  simp only [contextWord, indexWord, List.length_append, List.length_replicate,
    length_challengeWord, contextSize_eq]
  omega

/-- Classical advice `z k = contextWord k (c k)` has polynomial length (`Implemented`). -/
theorem contextWord_polynomial (c : ∀ k, Context k) :
    PolynomiallyBounded fun k => (contextWord k (c k)).length := by
  simpa only [length_contextWord] using context_polynomial

/-- Decode the index of a context word. Total on all words. -/
def contextIndex (z : List Bool) : ℕ := (z.take (n k)).count true

/-- The row block of a context word, i.e. its challenge word. -/
def contextRows (z : List Bool) : List Bool := z.drop (n k)

/-- Look up row `i` of a context word. Total on all words (short words are padded). -/
def contextRow (z : List Bool) (i : ℕ) : List Bool := listRow (rowSize k) i (contextRows k z)

theorem contextRows_contextWord (c : Context k) :
    contextRows k (contextWord k c) = challengeWord k (assemble k c.2) := by
  have := c.1.isLt
  unfold contextRows contextWord
  rw [List.drop_append_of_le_length (by simp [indexWord]),
    List.drop_of_length_le (by simp [indexWord]), List.nil_append]

theorem contextIndex_contextWord (c : Context k) : contextIndex k (contextWord k c) = c.1 := by
  have := c.1.isLt
  unfold contextIndex contextWord
  rw [List.take_append_of_le_length (by simp [indexWord]),
    List.take_of_length_le (by simp [indexWord])]
  simp [indexWord, List.count_replicate]

theorem contextRow_contextWord (c : Context k) (i : Fin (n k)) :
    contextRow k (contextWord k c) i = rowWord k (c.2 i) := by
  rw [contextRow, contextRows_contextWord, listRow_challengeWord]
  rfl

theorem contextWord_injective : Function.Injective (contextWord k) := fun c d h => by
  have hi := (contextIndex_contextWord k c).symm.trans
    ((congrArg (contextIndex k) h).trans (contextIndex_contextWord k d))
  have hr := (contextRows_contextWord k c).symm.trans
    ((congrArg (contextRows k) h).trans (contextRows_contextWord k d))
  have hc := challengeWord_injective k hr
  refine Prod.ext (Fin.ext hi) (funext fun i => Prod.ext ?_ ?_)
  · exact congrFun (congrArg Prod.fst hc) i
  · exact congrFun (congrArg Prod.snd hc) i

end QromOT.BatchOT.Grouped.Lattice.Certified
