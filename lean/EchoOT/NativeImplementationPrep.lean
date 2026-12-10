module

public import EchoOT.NativeImplementationBatchState
import Mathlib.Data.List.GetD

/-!
# Classical preparation of a native batch

The batch's ordinary input is the wrapped controller's original framed word.
It is placed in the logical block with its original layout. The only enabled
program is the one for that word's length.
-/

public section

namespace EchoOT.NativeImplementation

open LocalUC Cslib.Quantum Turing.MultiTapeTM

variable {O : LocalUC.Oracle}

@[expose] def batchWord (A : Controller O) (cap : ℕ → ℕ) (n : ℕ) (input : Word) : Word :=
  let gate := batchLayout A cap n 0
  let source := encPair encUnary encBits (n, input)
  let sourceBlock := source ++ List.replicate (cap n - source.length) false
  let selectors := (List.range (candidateCount A n)).map (fun i => i == input.length)
  List.replicate gate.offset false ++ sourceBlock ++ selectors ++
    List.replicate (1 + candidateCount A n * cap n) false

theorem batchWord_length (A : Controller O) (cap : ℕ → ℕ) (n : ℕ) (input : Word)
    (fits : (encPair encUnary encBits (n, input)).length ≤ cap n) :
    (batchWord A cap n input).length = batchWidth A cap n := by
  simp only [batchWord, batchWidth, batchLayout, batchRegisters,
    List.length_append, List.length_replicate, List.length_map, List.length_range]
  omega

theorem batchWord_source (A : Controller O) (cap : ℕ → ℕ) (n : ℕ) (input : Word)
    (fits : (encPair encUnary encBits (n, input)).length ≤ cap n)
    {logical : ℕ} (inside : logical ≤ cap n)
    (h : (batchLayout A cap n 0).offset + logical ≤ batchWidth A cap n) :
    inputState (batchWidth A cap n) (batchWord A cap n input) ∘ blockEmb _ h =
      inputState logical (encPair encUnary encBits (n, input)) := by
  let offset := (batchLayout A cap n 0).offset
  let source := encPair encUnary encBits (n,input)
  let padded := source ++ List.replicate (cap n - source.length) false
  have length : padded.length = cap n := by
    simp only [padded, List.length_append, List.length_replicate]
    exact Nat.add_sub_of_le fits
  funext j
  have sourceBit : offset + j.val < offset + cap n := Nat.add_lt_add_left
    (j.isLt.trans_le inside) _
  have large := (batchWord_length A cap n input fits).le
  rw [Function.comp_apply, ← readBit_fin (inputState (batchWidth A cap n) (batchWord A cap n input))
    (blockEmb _ h j), blockEmb_apply_val,
    readBit_inputState large]
  rw [Nat.add_comm j.val]
  have takeLeft : offset + j.val < (List.replicate offset false ++ padded).length := by
    simpa [length] using sourceBit
  unfold batchWord
  change (((List.replicate offset false ++ padded) ++ _) ++ _).getD (offset + j.val) false = _
  rw [List.getD_append _ _ _ _ (takeLeft.trans_le (by simp)),
    List.getD_append _ _ _ _ takeLeft,
    List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left]
  change padded.getD j.val false = source.getD j.val false
  by_cases active : j.val < source.length
  · exact List.getD_append _ _ _ _ active
  · have tail : source.length ≤ j.val := Nat.le_of_not_gt active
    unfold padded
    rw [List.getD_append_right _ _ _ _ tail]
    rw [List.getD_eq_default source false tail]
    simp

theorem batchWord_ready (A : Controller O) (cap : ℕ → ℕ) (n : ℕ) (input : Word)
    (fits : (encPair encUnary encBits (n, input)).length ≤ cap n) :
    BatchReady A cap n input.length (inputState (batchWidth A cap n) (batchWord A cap n input)) := by
  let L := batchLayout A cap n 0
  let S := List.replicate L.offset false
  let source := encPair encUnary encBits (n,input)
  let P := S ++ (source ++ List.replicate (cap n - source.length) false)
  let B := (List.range (candidateCount A n)).map (fun i => i == input.length)
  let Z := List.replicate (1 + candidateCount A n * cap n) false
  have wf : (batchWord A cap n input).length ≤ batchWidth A cap n :=
    (batchWord_length A cap n input fits).le
  have read (j : ℕ) : readBit (inputState (batchWidth A cap n) (batchWord A cap n input)) j =
      (P ++ B ++ Z).getD j false := readBit_inputState wf j
  have low : L.address ≤ L.offset := by simp [L, batchLayout, batchRegisters]
  have lenP : P.length = L.offset + cap n := by
    simp only [P, S, List.length_append, List.length_replicate]
    exact congrArg (L.offset + ·) (Nat.add_sub_of_le fits)
  have slots : B.length = candidateCount A n := by simp [B]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    change j < L.address at hj
    have head : j < S.length := by simpa [S] using hj.trans_le low
    have Phead : j < P.length := by rw [lenP]; exact hj.trans_le (low.trans (Nat.le_add_right _ _))
    rw [read, List.getD_append _ _ _ _ (by simp only [List.length_append]; omega),
      List.getD_append _ _ _ _ Phead]
    change (S ++ _).getD j false = _
    rw [List.getD_append _ _ _ _ head]
    simp [S]
  · have scratch : (batchLayout A cap n 0).scratch = (P ++ B).length := by
      simp only [List.length_append, lenP, slots, L, batchLayout, batchRegisters]
    rw [read, scratch, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    simp [Z]
  · intro i hi
    have selector : (batchLayout A cap n i).selector = P.length + i := by
      simp only [lenP, L, batchLayout, batchRegisters]
    have place : P.length + i < (P ++ B).length := by
      simp only [List.length_append, slots]
      omega
    rw [read, selector, List.getD_append _ _ _ _ place,
      List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem B _ (by rw [slots]; exact hi)]
    simp [B, Bool.beq_eq_decide_eq]

theorem batchWord_polytime (A : Controller O) {cap : ℕ → ℕ}
    (capTime : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × Word => batchWord A cap p.1 p.2)
      (encPair encUnary encBits) encBits := by
  let input := encPair encUnary encBits
  let C {T : Type} {out : T ↪ List Bool} (v : T) :
      ComputableInPolyTime (fun _ : ℕ × Word => v) input out := ComputableInPolyTime.const v
  let F := (bits_encList_polyTime encBool).2
  have zeros {count : ℕ × Word → ℕ} (time : ComputableInPolyTime count input encUnary) :
      ComputableInPolyTime (fun p => List.replicate (count p) false) input encBits :=
    F.comp (ComputableInPolyTime.replicate time (C false))
  have nTime := ComputableInPolyTime.fst encUnary encBits
  have xTime := ComputableInPolyTime.snd encUnary encBits
  have source := ComputableInPolyTime.encoding_comp (ComputableInPolyTime.id' (encIn := input))
  have srcLen := ComputableInPolyTime.length_bits_comp source
  have dims := (batchRegisters_polytime A).comp nTime
  have offset := ComputableInPolyTime.unary_add' dims.fst' dims.snd'
  have capVal := capTime.comp nTime
  have slots := (candidateCount_polytime A).comp nTime
  have count := ComputableTidilyInPolyTime.range.comp slots.tidy
  have wLen := ComputableInPolyTime.length_bits_comp xTime
  have flag : ComputableTidilyInPolyTime
      (fun p : (ℕ × Word) × ℕ => p.2 == p.1.2.length)
      (encPair input encUnary) encBool :=
    ComputableTidilyInPolyTime.unary_beq (ComputableTidilyInPolyTime.snd input encUnary)
      (wLen.tidy.comp (ComputableTidilyInPolyTime.fst input encUnary))
  have flags := F.comp (ComputableTidilyInPolyTime.mapWithInput count
    (f := fun p i => i == p.2.length) flag).computableInPolyTime
  have suffix := zeros (ComputableInPolyTime.unary_add' (C 1) (ComputableInPolyTime.unary_mul' slots capVal))
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsAppend (zeros offset)
        (ComputableInPolyTime.bitsAppend source (zeros (ComputableInPolyTime.unary_sub' capVal srcLen))))
      flags)
    suffix

theorem batchFits_real_view (A : Controller O) (cap : ℕ → ℕ) (n : ℕ) (word : Word)
    (bounded : ∀ i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n) :
    let x := A.read n word
    x.length < candidateCount A n ∧ (encPair encUnary encBits (n,x)).length ≤ cap n := by
  dsimp only
  let x := A.read n word
  have hx := A.read_length_le n word
  change x.length ≤ A.receive.eval n + 1 at hx
  have inside : x.length < candidateCount A n := by
    change x.length < A.receive.eval n + 2
    omega
  have width := bounded x.length inside
  have input := (A.circuit.wellFormed n x.length).input_le
  change 2 * n + 1 + x.length + (A.circuit.description n x.length).quantumInputWidth ≤
    (A.circuit.description n x.length).width at input
  have frameLen : (encPair encUnary encBits (n,x)).length = 2 * n + 1 + x.length := by
    simp [encUnary_apply, encBits_apply, Nat.mul_comm]
  exact ⟨inside, by rw [frameLen]; omega⟩

/-- The prepared batch takes the exact capped native word and the original
quantum input. Its logical result is the source native run on that same word
and oracle, while any inactive candidate's garbage is private. -/
theorem batch_run_prepared (A : Controller O) (cap : ℕ → ℕ) (n : ℕ) (word : Word)
    (bounded : ∀ i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (H : (Fin (batchRegisters A n).1 → Bool) → Fin (batchRegisters A n).2 → Bool)
    (ψ : Qubits (A.circuit.description n (A.read n word).length).quantumInputWidth) :
    let x := A.read n word
    let inside := (batchFits_real_view A cap n word bounded).1
    let E := batchSourceBlock A cap n x.length bounded inside
    let prepared := inputState (batchWidth A cap n) (batchWord A cap n x)
    Circuit.eval (OracleCircuit.toCircuit (batchWidth A cap n) H (batchProgram A cap n))
      (embedState E prepared (A.circuit.initialState n x ψ)) ∈
      Retains E (BatchReady A cap n x.length)
        (Circuit.eval (OracleCircuit.toCircuit (A.circuit.description n x.length).width H
          (A.circuit.description n x.length).instructions) (A.circuit.initialState n x ψ)) := by
  dsimp only
  apply batchProgram_retains
  apply Retains.embed_mem
  exact batchWord_ready A cap n (A.read n word) (batchFits_real_view A cap n word bounded).2

end EchoOT.NativeImplementation
