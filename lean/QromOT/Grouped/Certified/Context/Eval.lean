import QromOT.Grouped.Certified.Context.Word

/-! # W5: a uniform polynomial-time evaluator for the column challenge

`assembleEval (k, (z, x))` reads the index and the rows of the context word `z` and replaces the
indexed row by the row word of `unpack k x`, computed bit by bit with `rematrix` and `rekey`
exactly as in `unpack`. It is total on all inputs and agrees with
`challengeWord k (assemble k (Function.update c.2 c.1 (unpack k x)))` whenever
`z = contextWord k c`, for **every** word `x` (short and long words included, since `unpack` is
total and the evaluator calls the same `rematrix` and `rekey`).

`assembleWord` is the same map on the raw program input of `IsOraclePPT`/`IsQPTWithAdvice`:
security parameter in unary and the word `encProd encBits encBits (z, x)` (advice `z`, sample
`x`), split with the total parsers `undelimit` and `dropDelimited`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing FS.Growing.Regev
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.BitString (listRow)

/-- Structured evaluator input: security parameter, context word, sample word. -/
abbrev EvalInput := ℕ × (List Bool × List Bool)
abbrev encEvalInput : EvalInput ↪ List Bool := encProd encUnary (encProd encBits encBits)

/-- The row word of a sample: `rowWord k (unpack k x)`, written with the bit programs. -/
def sampleRow (k : ℕ) (x : List Bool) : List Bool :=
  Kernel.raw (rematrix k x) ++ Kernel.raw (rekey k x)

theorem sampleRow_eq (k : ℕ) (x : List Bool) : sampleRow k x = rowWord k (unpack k x) := rfl

/-- Replace row `contextIndex k z` of the row block of `z` by the row of the sample. -/
def assembleEval (y : EvalInput) : List Bool :=
  (List.range (n y.1)).flatMap fun i =>
    if i = contextIndex y.1 y.2.1 then sampleRow y.1 y.2.2
    else contextRow y.1 y.2.1 i

/-! ### Correctness on every sample word -/

theorem assembleEval_eq (k : ℕ) (c : Context k) (x : List Bool) :
    assembleEval (k, (contextWord k c, x)) =
      challengeWord k (assemble k (Function.update c.2 c.1 (unpack k x))) := by
  rw [challengeWord_assemble, assembleEval, List.flatMap_def]
  congr 1
  refine List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_ofFn])
    fun i h1 h2 => ?_
  have hi : i < n k := by simpa only [List.length_map, List.length_range] using h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
    contextIndex_contextWord, sampleRow_eq]
  have hr := contextRow_contextWord k c ⟨i, hi⟩
  by_cases h : i = c.1.val
  · subst h
    simp only [↓reduceIte, Fin.eta, Function.update_self]
  · have h' : (⟨i, hi⟩ : Fin (n k)) ≠ c.1 := fun e => h (congrArg Fin.val e)
    simp only [h, ↓reduceIte]
    rw [Function.update_of_ne h', ← hr]

/-! ### Polynomial time -/

section
variable {I : Type} {e : I ↪ List Bool} {b : I → ℕ} {z : I → List Bool}

theorem rowSize_ppt (hb : FS.Asym.GrowthTime.U e b) : FS.Asym.GrowthTime.U e (fun a => rowSize (b a)) :=
  unary_add' (aSize_ppt.comp hb) (keySize_ppt.comp hb)

/-- Index lookup on a computed context word. -/
theorem contextIndex_ppt (hb : FS.Asym.GrowthTime.U e b) (hz : ComputableInPolyTime z e encBits) :
    FS.Asym.GrowthTime.U e (fun a => contextIndex (b a) (z a)) :=
  bitsCountWithInput (bitsTakeWithInput hz (n_ppt.comp hb)) (const true)

/-- The row block of a computed context word. -/
theorem contextRows_ppt (hb : FS.Asym.GrowthTime.U e b) (hz : ComputableInPolyTime z e encBits) :
    ComputableInPolyTime (fun a => contextRows (b a) (z a)) e encBits :=
  bitsDropWithInput hz (n_ppt.comp hb)

/-- Row lookup on a computed context word at a computed unary row index. -/
theorem contextRow_ppt {i : I → ℕ} (hb : FS.Asym.GrowthTime.U e b) (hz : ComputableInPolyTime z e encBits)
    (hi : FS.Asym.GrowthTime.U e i) :
    ComputableInPolyTime (fun a => contextRow (b a) (z a) (i a)) e encBits :=
  bitsRowWithInput (rowSize_ppt hb) hi (contextRows_ppt hb hz)

/-- The sample row of a computed word. -/
theorem sampleRow_ppt {x : I → List Bool} (hb : FS.Asym.GrowthTime.U e b)
    (hx : ComputableInPolyTime x e encBits) :
    ComputableInPolyTime (fun a => sampleRow (b a) (x a)) e encBits :=
  bitsAppend (rematrix_ppt hb hx) (rekey_ppt hb hx)
end

theorem assembleEval_ppt : ComputableInPolyTime assembleEval encEvalInput encBits := by
  have hk : FS.Asym.GrowthTime.U encEvalInput (fun y => y.1) := fst _ _
  have hz : ComputableInPolyTime (fun y : EvalInput => y.2.1) encEvalInput encBits :=
    (snd _ _).fst'
  have hx : ComputableInPolyTime (fun y : EvalInput => y.2.2) encEvalInput encBits :=
    (snd _ _).snd'
  unfold assembleEval
  apply flatMapToBitsWithInput (range.comp (n_ppt.comp hk))
  have hp := fst encEvalInput encUnary
  have hj := snd encEvalInput encUnary
  exact ite_decide
    (unary_decide_eq hj (contextIndex_ppt (hk.comp hp) (hz.comp hp)))
    (sampleRow_ppt (hk.comp hp) (hx.comp hp))
    (contextRow_ppt (hk.comp hp) (hz.comp hp) hj)

/-! ### The raw program input -/

/-- The evaluator on the raw input `(k, w)` of a word program, `w = encProd encBits encBits (z, x)`.
Malformed `w` are parsed by the total `undelimit`/`dropDelimited`. -/
def assembleWord (y : ℕ × List Bool) : List Bool :=
  assembleEval (y.1, (Cslib.Encoding.undelimit y.2, Cslib.Encoding.dropDelimited y.2))

theorem assembleWord_ppt : ComputableInPolyTime assembleWord (encProd encUnary encBits) encBits :=
  assembleEval_ppt.comp ((fst _ _).prod
    ((ComputableInPolyTime.undelimit.comp (snd _ _)).prod
      (ComputableInPolyTime.dropDelimited.comp (snd _ _))))

theorem assembleWord_eq (k : ℕ) (c : Context k) (x : List Bool) :
    assembleWord (k, encProd encBits encBits (contextWord k c, x)) =
      challengeWord k (assemble k (Function.update c.2 c.1 (unpack k x))) := by
  simp only [assembleWord, encProd_apply, encBits_apply, Cslib.Encoding.undelimit_delimit_append,
    Cslib.Encoding.dropDelimited_delimit_append]
  exact assembleEval_eq k c x

/-- **W5 / L4b.** One uniform polynomial-time map, run on the program input
`(k, encProd encBits encBits (z, x))` with the context word `z = contextWord k c` as classical
advice and an arbitrary sample word `x`, outputs the word of the column challenge of `wordTest`. -/
theorem assemble_ppt : ∃ f : ℕ × List Bool → List Bool,
    ComputableInPolyTime f (encProd encUnary encBits) encBits ∧
    ∀ k (c : Context k) (x : List Bool),
      f (k, encProd encBits encBits (contextWord k c, x)) =
        challengeWord k (assemble k (Function.update c.2 c.1 (unpack k x))) :=
  ⟨assembleWord, assembleWord_ppt, assembleWord_eq⟩

/-! ### Word-level form of `wordTest` -/

/-- `wordTest` factors through the evaluator and the total decoder `challengeOf`. -/
theorem wordTest_eq_word (k : ℕ) (f : Switch.Test (shape k)) (c : Context k) (x : List Bool) :
    wordTest k f c x =
      f (challengeOf k (assembleWord (k, encProd encBits encBits (contextWord k c, x)))) := by
  rw [assembleWord_eq, challengeOf_challengeWord]
  rfl

end QromOT.BatchOT.Grouped.Lattice.Certified
