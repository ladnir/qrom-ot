module

public import EchoOT.NativeImplementationTransfer

/-!
# Copy the selected native command

Each virtual program declares a possibly different output width. Its
actual output is copied into the wrapper's common private command block.
The measured private readout can then use the bad prefix without exposing
the wrapped command to either party port.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum Turing.MultiTapeTM

@[expose] def selectedCopies (options : List ℕ) (first src dst : ℕ) (num : ℕ → ℕ) :
    List GateCode :=
  options.flatMap fun i => controlledCopies (first + i) src dst (num i)

theorem selectedCopies_polytime {X : Type} {enc : X ↪ List Bool}
    {options : X → List ℕ} {first src dst : X → ℕ} {num : X × ℕ → ℕ}
    (optTime : ComputableInPolyTime options enc (encList encUnary))
    (firstTime : ComputableInPolyTime first enc encUnary)
    (srcTime : ComputableInPolyTime src enc encUnary)
    (dstTime : ComputableInPolyTime dst enc encUnary)
    (numTime : ComputableInPolyTime num (encPair enc encUnary) encUnary) :
    ComputableInPolyTime (fun x => selectedCopies (options x) (first x) (src x) (dst x)
      (fun i => num (x,i))) enc (encList encGateCode) := by
  have f := ComputableInPolyTime.fst enc encUnary
  have s := ComputableInPolyTime.snd enc encUnary
  have stage := controlledCopies_polytime
    (ComputableInPolyTime.unary_add' (firstTime.comp f) s) (srcTime.comp f) (dstTime.comp f) numTime
  exact (ComputableTidilyInPolyTime.flatMapWithInput optTime.tidy
    (f := fun x i => controlledCopies (first x + i) (src x) (dst x) (num (x,i)))
    stage.tidy).computableInPolyTime

theorem selectedCopies_classical {width slots first src dst : ℕ} {num : ℕ → ℕ} (options : List ℕ)
    (indices : ∀ i ∈ options, i < slots)
    (before : ∀ i ∈ options, src + num i ≤ first)
    (after : first + slots ≤ dst)
    (fits : ∀ i ∈ options, dst + num i ≤ width) :
    GateCode.IsClassical width (selectedCopies options first src dst num) := by
  intro g hg
  obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hg
  have upper := indices i hi
  have sb := before i hi
  have fit := fits i hi
  exact controlledCopies_classical (by omega) (by omega) fit
    (Or.inr (Or.inr (by omega))) g mem

theorem selectedCopies_run {width slots first src dst chosen : ℕ} {num : ℕ → ℕ}
    (options : List ℕ) (nodup : options.Nodup)
    (indices : ∀ i ∈ options, i < slots)
    (before : ∀ i ∈ options, src + num i ≤ first)
    (after : first + slots ≤ dst)
    (fits : ∀ i ∈ options, dst + num i ≤ width)
    (x : Fin width → Bool)
    (flags : ∀ i ∈ options, readBit x (first + i) = decide (i = chosen)) :
    GateCode.classicalRun (selectedCopies options first src dst num) x =
      if chosen ∈ options then GateCode.classicalRun (copyCodes src dst (num chosen)) x else x := by
  classical
  induction options generalizing x with
  | nil => simp [selectedCopies, GateCode.classicalRun_nil]
  | cons i is ih =>
    have head : i ∈ i :: is := List.mem_cons_self
    have iSlots := indices i head
    have source := before i head
    have target := fits i head
    have disjoint : src + num i ≤ dst := by omega
    have iSel : first + i < width := by omega
    have selFree : first + i < dst := by omega
    have n := (List.nodup_cons.mp nodup).2
    have idx (j : ℕ) (hj : j ∈ is) := indices j (List.mem_cons_of_mem _ hj)
    have pre (j : ℕ) (hj : j ∈ is) := before j (List.mem_cons_of_mem _ hj)
    have ff (j : ℕ) (hj : j ∈ is) := fits j (List.mem_cons_of_mem _ hj)
    have f (j : ℕ) (hj : j ∈ is) := flags j (List.mem_cons_of_mem _ hj)
    unfold selectedCopies
    rw [List.flatMap_cons, GateCode.classicalRun_append,
      controlledCopies_run iSel disjoint target (Or.inl selFree), flags i head]
    by_cases choose : i = chosen
    · subst i
      simp only [decide_true, ite_true, List.mem_cons_self]
      let stored := GateCode.classicalRun (copyCodes src dst (num chosen)) x
      have carry (j : ℕ) (hj : j ∈ is) : readBit stored (first+j) = decide (j = chosen) := by
        have good := idx j hj
        have outside : ¬ (dst ≤ first+j ∧ first+j < dst + num chosen) := by omega
        rw [copyCodes_run (Or.inl disjoint) target, ite_eq_right outside, Bool.xor_false]
        exact f j hj
      have skipped := (List.nodup_cons.mp nodup).1
      simpa only [selectedCopies, ite_eq_right skipped] using ih n idx pre ff stored carry
    · simpa only [selectedCopies, decide_eq_false choose, Bool.false_eq_true, ite_false,
        List.mem_cons, Ne.symm choose, false_or] using ih n idx pre ff x f

section Controller

open LocalUC

variable {O : Oracle}

@[expose] def controllerOutput (A : Controller O) (cap : ℕ → ℕ) (n dst : ℕ) : List GateCode :=
  let L := batchLayout A cap n 0
  selectedCopies (List.range (candidateCount A n)) L.selector L.offset dst
    (fun i => (A.circuit.description n i).outputWidth)

private theorem output_before (A : Controller O) (cap : ℕ → ℕ) (n i : ℕ)
    (h : (A.circuit.description n i).width ≤ cap n) :
    (batchLayout A cap n 0).offset + (A.circuit.description n i).outputWidth ≤
      (batchLayout A cap n 0).selector := by
  have out := (A.circuit.wellFormed n i).output_le
  simp only [batchLayout, batchRegisters]
  omega

theorem controllerOutput_classical (A : Controller O) (cap : ℕ → ℕ)
    (n dst width : ℕ) (guard : batchWidth A cap n ≤ dst) (fits : dst + cap n ≤ width)
    (bounded : ∀ i < candidateCount A n, (A.circuit.description n i).width ≤ cap n) :
    GateCode.IsClassical width (controllerOutput A cap n dst) := by
  have after : (batchLayout A cap n 0).selector + candidateCount A n ≤ dst := by
    unfold batchWidth at guard
    simp only [batchLayout, batchRegisters, Nat.add_zero] at guard ⊢
    omega
  exact selectedCopies_classical _ (fun _ hi => List.mem_range.mp hi)
    (fun i hi => output_before A cap n i (bounded i (List.mem_range.mp hi))) after
    (fun i hi => by
      have out := (A.circuit.wellFormed n i).output_le
      have bound := bounded i (List.mem_range.mp hi)
      omega)

set_option maxHeartbeats 1000000 in
theorem controllerOutput_polytime (A : Controller O) {cap dst : ℕ → ℕ}
    (capTime : ComputableInPolyTime cap encUnary encUnary)
    (dstTime : ComputableInPolyTime dst encUnary encUnary) :
    ComputableInPolyTime (fun n => controllerOutput A cap n (dst n))
      encUnary (encList encGateCode) := by
  let N := encPair encUnary encUnary
  have pair := (ComputableInPolyTime.id' (encIn := encUnary)).prod
    (ComputableInPolyTime.const (encOut := encUnary) 0)
  have layout := (batchLayout_polytime A capTime).comp pair
  have size : ComputableInPolyTime (fun a : ℕ × ℕ => (⟨a.1,a.2⟩ : OracleInputSize))
      N encOracleInputSize :=
    encOracleInputSize_mk_polyTime (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have time := encOracleCircuitDescription_outputWidth_polyTime
    (A.circuit.computableInPolyTime_description.comp size)
  have candidates := ComputableTidilyInPolyTime.range.computableInPolyTime.comp (candidateCount_polytime A)
  exact selectedCopies_polytime candidates (encProgramLayout_selector_polyTime layout)
    (encProgramLayout_offset_polyTime layout) dstTime time

theorem controllerOutput_run (A : Controller O) (cap : ℕ → ℕ)
    (n dst width : ℕ) (guard : batchWidth A cap n ≤ dst) (fits : dst + cap n ≤ width)
    (bounded : ∀ i < candidateCount A n, (A.circuit.description n i).width ≤ cap n)
    (chosen : ℕ) (active : chosen < candidateCount A n) (x : Fin width → Bool)
    (flags : ∀ i < candidateCount A n, readBit x (batchLayout A cap n i).selector = decide (i = chosen)) :
    GateCode.classicalRun (controllerOutput A cap n dst) x = GateCode.classicalRun
      (copyCodes (batchLayout A cap n 0).offset dst (A.circuit.description n chosen).outputWidth) x := by
  have after : (batchLayout A cap n 0).selector + candidateCount A n ≤ dst := by
    unfold batchWidth at guard
    simp only [batchLayout, batchRegisters, Nat.add_zero] at guard ⊢
    omega
  have atFlag (i : ℕ) : (batchLayout A cap n 0).selector + i = (batchLayout A cap n i).selector := by
    simp [batchLayout]
  have formula := selectedCopies_run (num := fun i => (A.circuit.description n i).outputWidth)
    (List.range (candidateCount A n)) List.nodup_range
    (fun _ hi => List.mem_range.mp hi)
    (fun i hi => output_before A cap n i (bounded i (List.mem_range.mp hi))) after
    (fun i hi => by
      have out := (A.circuit.wellFormed n i).output_le
      have bound := bounded i (List.mem_range.mp hi)
      omega)
    x (fun i hi => by rw [atFlag]; exact flags i (List.mem_range.mp hi))
  simpa only [controllerOutput, List.mem_range, ite_eq_left active] using formula

end Controller

end EchoOT.NativeImplementation
