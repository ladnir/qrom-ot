module

public import EchoOT.NativeImplementationMemory

/-!
# One-hot transfer into and out of a native activation

Each possible input length has a different starting wire for the retained
register. Native controlled swaps exchange the selected block with the
wrapper's fixed storage. The other candidates leave the register intact.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum Turing.MultiTapeTM

@[expose] def transfers (options : List ℕ) (first : ℕ) (loc : ℕ → ℕ) (dst count : ℕ) :
    List GateCode :=
  options.flatMap fun i => guardedSwapBlocks (first+i) (loc i) dst count

theorem transfers_polytime {X : Type} {enc : X ↪ List Bool}
    {choices : X → List ℕ} {sel dst count : X → ℕ} {loc : X × ℕ → ℕ}
    (optionsTime : ComputableInPolyTime choices enc (encList encUnary))
    (selTime : ComputableInPolyTime sel enc encUnary)
    (locTime : ComputableInPolyTime loc (encPair enc encUnary) encUnary)
    (dstTime : ComputableInPolyTime dst enc encUnary)
    (countTime : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime (fun x => transfers (choices x) (sel x) (fun i => loc (x,i)) (dst x) (count x))
      enc (encList encGateCode) := by
  have fst := ComputableInPolyTime.fst enc encUnary
  have snd := ComputableInPolyTime.snd enc encUnary
  have stage := guardedSwapBlocks_polytime (ComputableInPolyTime.unary_add' (selTime.comp fst) snd)
    locTime (dstTime.comp fst) (countTime.comp fst)
  exact (ComputableTidilyInPolyTime.flatMapWithInput optionsTime.tidy
    (f := fun x i => guardedSwapBlocks (sel x+i) (loc (x,i)) (dst x) (count x))
    stage.tidy).computableInPolyTime

@[simp] theorem transfers_length (options : List ℕ) (first : ℕ) (loc : ℕ → ℕ) (dst count : ℕ) :
    (transfers options first loc dst count).length = options.length * (3 * count) := by
  induction options with
  | nil => simp [transfers]
  | cons i is ih =>
    rw [transfers, List.flatMap_cons, List.length_append, guardedSwapBlocks_length,
      show is.flatMap _ = transfers is first loc dst count from rfl, ih]
    simp [Nat.add_mul, Nat.add_comm]

theorem transfers_classical {width slots first dst count : ℕ} {loc : ℕ → ℕ} (options : List ℕ)
    (index : ∀ i ∈ options, i < slots)
    (before : ∀ i ∈ options, loc i + count ≤ first)
    (after : first + slots ≤ dst) (fits : dst + count ≤ width) :
    GateCode.IsClassical width (transfers options first loc dst count) := by
  intro g hg
  obtain ⟨i, hi, wire⟩ := List.mem_flatMap.mp hg
  have low := before i hi
  have ih := index i hi
  exact guardedSwapBlocks_classical (by omega) fits (by omega)
    (fun j hj => ⟨by omega, by omega⟩) g wire

/-- On a one-hot classical history the generated transfer applies the
selected exchange, and no other exchange, to the coherent memory state. -/
theorem transfers_eval_ket {width slots first dst count chosen : ℕ} {loc : ℕ → ℕ}
    (options : List ℕ) (nodup : options.Nodup)
    (index : ∀ i ∈ options, i < slots)
    (before : ∀ i ∈ options, loc i + count ≤ first)
    (after : first + slots ≤ dst) (fits : dst + count ≤ width)
    (x : Fin width → Bool)
    (choice : ∀ i ∈ options, readBit x (first+i) = decide (i = chosen)) :
    Circuit.eval (Circuit.ofCodes width (transfers options first loc dst count)) (ket x) =
      if chosen ∈ options then
        Circuit.eval (Circuit.ofCodes width (swapBlocks (loc chosen) dst count)) (ket x)
      else ket x := by
  classical
  induction options generalizing x with
  | nil => simp [transfers, Circuit.ofCodes_nil, Circuit.eval_nil]
  | cons i is ih =>
    have hi := index i (List.mem_cons_self ..)
    have lo := before i (List.mem_cons_self ..)
    have separate : loc i + count ≤ dst := by omega
    have n := (List.nodup_cons.mp nodup).2
    have idx (j : ℕ) (hj : j ∈ is) := index j (List.mem_cons_of_mem _ hj)
    have pre (j : ℕ) (hj : j ∈ is) := before j (List.mem_cons_of_mem _ hj)
    let sel : Fin width := ⟨first+i,by omega⟩
    have selWord : x sel = decide (i = chosen) := (readBit_fin x sel).symm.trans
      (choice i (List.mem_cons_self ..))
    have away (j : ℕ) (hj : j < count) : sel.val ≠ loc i+j ∧ sel.val ≠ dst+j := by
      change first+i ≠ loc i+j ∧ first+i ≠ dst+j
      omega
    unfold transfers
    rw [List.flatMap_cons, Circuit.ofCodes_append, Circuit.eval_append]
    change (Circuit.ofCodes width (transfers is first loc dst count)).eval
        ((Circuit.ofCodes width (guardedSwapBlocks sel.val (loc i) dst count)).eval (ket x)) = _
    rw [guardedSwapBlocks_eval_ket sel separate fits away, selWord]
    by_cases pick : i = chosen
    · simp only [pick, decide_true, ite_true, List.mem_cons_self]
      let v := GateCode.classicalRun (swapBlocks (loc i) dst count) x
      have exec : (Circuit.ofCodes width (swapBlocks (loc i) dst count)).eval (ket x) = ket v :=
        Circuit.eval_ofCodes_ket (swapBlocks_classical separate fits) x
      have carry (j : ℕ) (jtail : j ∈ is) : readBit v (first+j) = decide (j = chosen) := by
        have potential := idx j jtail
        rw [swapBlocks_run separate fits, ite_eq_right (by omega), ite_eq_right (by omega)]
        exact choice j (List.mem_cons_of_mem _ jtail)
      have tail := ih n idx pre v carry
      have excluded : chosen ∉ is := pick ▸ (List.nodup_cons.mp nodup).1
      rw [← pick, exec]
      simpa only [ite_eq_right excluded] using tail
    · have tail := ih n idx pre x (fun j hj => choice j (List.mem_cons_of_mem _ hj))
      simpa only [decide_eq_false pick, Bool.false_eq_true, ite_false,
        List.mem_cons, Ne.symm pick, false_or] using tail

section Controller

open LocalUC

inductive MemoryPort where
  | input
  | retained

variable {O : Oracle}

@[expose] def memoryStart (port : MemoryPort) (A : Controller O) (cap : ℕ → ℕ) (n i : ℕ) : ℕ :=
  let offset := (batchLayout A cap n i).offset
  offset + match port with
    | .input => 2 * n + 1 + i
    | .retained => (A.circuit.description n i).outputWidth

@[expose] def controllerTransfers (port : MemoryPort) (A : Controller O) (cap : ℕ → ℕ)
    (n dst : ℕ) : List GateCode :=
  transfers (List.range (candidateCount A n)) (batchLayout A cap n 0).selector
    (memoryStart port A cap n) dst (A.workspace n)

theorem memoryStart_before (port : MemoryPort) (A : Controller O) (cap : ℕ → ℕ) (n i : ℕ)
    (h : (A.circuit.description n i).width ≤ cap n) :
    memoryStart port A cap n i + A.workspace n ≤ (batchLayout A cap n 0).selector := by
  have input := (A.circuit.wellFormed n i).input_le
  have output := A.output_width n i
  rw [A.input_width] at input
  change 2 * n + 1 + i + A.workspace n ≤ (A.circuit.description n i).width at input
  cases port <;>
    simp only [memoryStart, batchLayout, batchRegisters] <;> omega

theorem controllerTransfers_classical (port : MemoryPort) (A : Controller O) (cap : ℕ → ℕ)
    (n dst width : ℕ) (guard : batchWidth A cap n ≤ dst) (fits : dst + A.workspace n ≤ width)
    (bounded : ∀ i < candidateCount A n, (A.circuit.description n i).width ≤ cap n) :
    GateCode.IsClassical width (controllerTransfers port A cap n dst) := by
  have after : (batchLayout A cap n 0).selector + candidateCount A n ≤ dst := by
    unfold batchWidth at guard
    simp only [batchLayout, batchRegisters, Nat.add_zero] at guard ⊢
    omega
  exact transfers_classical _ (fun _ hi => List.mem_range.mp hi)
    (fun i hi => memoryStart_before port A cap n i (bounded i (List.mem_range.mp hi))) after fits

theorem workspace_polytime (A : Controller O) :
    ComputableInPolyTime A.workspace encUnary encUnary := by
  have size : ComputableInPolyTime (fun n => (⟨n,0⟩ : OracleInputSize))
      encUnary encOracleInputSize :=
    encOracleInputSize_mk_polyTime ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
  have old := encOracleCircuitDescription_quantumInputWidth_polyTime
    (A.circuit.computableInPolyTime_description.comp size)
  exact old.of_enc_eq (fun n => by rw [← A.input_width n 0]; rfl)

set_option maxHeartbeats 1000000 in
theorem controllerTransfers_polytime (port : MemoryPort) (A : Controller O) {cap dst : ℕ → ℕ}
    (capTime : ComputableInPolyTime cap encUnary encUnary)
    (dstTime : ComputableInPolyTime dst encUnary encUnary) :
    ComputableInPolyTime (fun n => controllerTransfers port A cap n (dst n))
      encUnary (encList encGateCode) := by
  let N := encPair encUnary encUnary
  have pair := (ComputableInPolyTime.id' (encIn := encUnary)).prod
    (ComputableInPolyTime.const (encOut := encUnary) 0)
  have origin := encProgramLayout_selector_polyTime ((batchLayout_polytime A capTime).comp pair)
  have ins : ComputableInPolyTime (fun a : ℕ × ℕ => (⟨a.1,a.2⟩ : OracleInputSize))
      N encOracleInputSize :=
    encOracleInputSize_mk_polyTime (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have d := A.circuit.computableInPolyTime_description.comp ins
  have offset := encProgramLayout_offset_polyTime (batchLayout_polytime A capTime)
  have loc : ComputableInPolyTime (fun a : ℕ × ℕ => memoryStart port A cap a.1 a.2) N encUnary := by
    cases port with
    | input =>
      have sec := ComputableInPolyTime.fst encUnary encUnary
      have len := ComputableInPolyTime.snd encUnary encUnary
      have two := ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.const (encOut := encUnary) 2) sec
      exact ComputableInPolyTime.unary_add' offset (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' two (ComputableInPolyTime.const 1)) len)
    | retained =>
      exact ComputableInPolyTime.unary_add' offset (encOracleCircuitDescription_outputWidth_polyTime d)
  have candidates := ComputableTidilyInPolyTime.range.computableInPolyTime.comp (candidateCount_polytime A)
  exact transfers_polytime candidates origin loc dstTime (workspace_polytime A)

theorem controllerTransfers_eval_ket (port : MemoryPort) (A : Controller O) (cap : ℕ → ℕ)
    (n dst width : ℕ) (guard : batchWidth A cap n ≤ dst) (fits : dst + A.workspace n ≤ width)
    (bounded : ∀ i < candidateCount A n, (A.circuit.description n i).width ≤ cap n)
    (chosen : ℕ) (active : chosen < candidateCount A n) (x : Fin width → Bool)
    (flags : ∀ i < candidateCount A n, readBit x (batchLayout A cap n i).selector = decide (i = chosen)) :
    Circuit.eval (Circuit.ofCodes width (controllerTransfers port A cap n dst)) (ket x) =
      Circuit.eval (Circuit.ofCodes width (swapBlocks (memoryStart port A cap n chosen) dst (A.workspace n)))
        (ket x) := by
  have after : (batchLayout A cap n 0).selector + candidateCount A n ≤ dst := by
    unfold batchWidth at guard
    simp only [batchLayout, batchRegisters, Nat.add_zero] at guard ⊢
    omega
  have atFlag (i : ℕ) : (batchLayout A cap n 0).selector + i = (batchLayout A cap n i).selector := by
    simp [batchLayout]
  have formula := transfers_eval_ket (loc := memoryStart port A cap n)
    (List.range (candidateCount A n)) List.nodup_range
    (fun _ hi => List.mem_range.mp hi)
    (fun i hi => memoryStart_before port A cap n i (bounded i (List.mem_range.mp hi)))
    after fits x (fun i hi => by rw [atFlag]; exact flags i (List.mem_range.mp hi))
  simpa only [controllerTransfers, List.mem_range, ite_eq_left active] using formula

end Controller

end EchoOT.NativeImplementation
