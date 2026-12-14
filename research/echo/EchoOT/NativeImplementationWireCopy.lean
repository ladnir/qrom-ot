module

public import EchoOT.NativeImplementationClassical
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.List.GetD

/-!
# Moving native classical outputs into a contiguous layout

The output locations of a reversible classical block can repeat. The
writer copies them in wire order into a disjoint target block, using one
CNOT per bit. A binary wire index is capped before unary gate encoding.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum Turing.MultiTapeTM

@[expose] def scatterCopies (dst : ℕ) (src : List ℕ) : List GateCode :=
  src.zipIdx.map fun p => (false, dst + p.2, [min dst p.1])

@[simp] theorem scatterCopies_length (dst : ℕ) (src : List ℕ) :
    (scatterCopies dst src).length = src.length := by simp [scatterCopies]

theorem scatterCopies_classical {dst width : ℕ} {src : List ℕ}
    (source : ∀ p ∈ src, p < dst) (fits : dst + src.length ≤ width) :
    GateCode.IsClassical width (scatterCopies dst src) := by
  intro g hg
  obtain ⟨⟨p,i⟩, record, rfl⟩ := List.mem_map.mp hg
  obtain ⟨hi, fromList⟩ := List.mem_zipIdx' record
  have hp : p < dst := source p (fromList ▸ List.getElem_mem hi)
  have bd : dst + i < width := by omega
  have bs : p < width := by omega
  have ne : dst + i ≠ p := by omega
  simp [GateCode.WellFormed, Nat.min_eq_right hp.le, bd, bs, ne]

theorem scatterCopies_run {dst width : ℕ} {src : List ℕ}
    (source : ∀ p ∈ src, p < dst) (fits : dst + src.length ≤ width)
    (x : Fin width → Bool) (j : ℕ) :
    readBit (GateCode.classicalRun (scatterCopies dst src) x) j =
      (readBit x j ^^
        if dst ≤ j ∧ j < dst + src.length then readBit x (src.getD (j-dst) 0) else false) := by
  induction src using List.reverseRecOn generalizing j with
  | nil =>
    have none : ¬(dst ≤ j ∧ j < dst + ([] : List ℕ).length) := by simp
    simp only [scatterCopies, List.zipIdx_nil, List.map_nil, GateCode.classicalRun_nil,
      ite_eq_right none, Bool.xor_false]
  | append_singleton src p ih =>
    have source' : ∀ q ∈ src, q < dst := fun q h => source q (List.mem_append_left _ h)
    have hp : p < dst := source p (by simp)
    have fits' : dst + src.length ≤ width := by simp at fits; omega
    have newFits : dst + src.length < width := by simp at fits; omega
    have codes : scatterCopies dst (src ++ [p]) =
        scatterCopies dst src ++ [(false, dst + src.length, [p])] := by
      simp [scatterCopies, List.zipIdx_append, Nat.min_eq_right hp.le]
    rw [codes, GateCode.classicalRun_append]
    change readBit (GateCode.classicalStep (false, dst + src.length,[p])
      (GateCode.classicalRun (scatterCopies dst src) x)) j = _
    simp only [GateCode.readBit_classicalStep, List.all_cons, List.all_nil, Bool.and_true]
    rw [ih source' fits', ih source' fits', ite_eq_right (show ¬(dst ≤ p ∧ p < dst + src.length) by omega),
      Bool.xor_false]
    by_cases new : j = dst + src.length
    · subst j
      have start : dst ≤ dst + src.length := Nat.le_add_right _ _
      rw [ite_eq_right (by omega), Bool.xor_false]
      simp only [newFits, eq_self, true_and, decide_true, Bool.true_and, List.length_append,
        List.length_singleton]
      rw [ite_eq_left ⟨start, by omega⟩, Nat.add_sub_cancel_left,
        List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      rfl
    · have old : (dst ≤ j ∧ j < dst + (src ++ [p]).length) ↔ dst ≤ j ∧ j < dst + src.length := by
        simp only [List.length_append, List.length_singleton]; omega
      have skip : ¬(j = dst + src.length ∧ dst + src.length < width) := fun h => new h.1
      simp only [skip, decide_false, Bool.false_and, Bool.xor_false, old]
      by_cases inBlock : dst ≤ j ∧ j < dst + src.length
      · simp only [ite_eq_left inBlock, List.getD_append _ _ _ _ (show j - dst < src.length by omega)]
      · simp only [ite_eq_right inBlock]

theorem scatterCopies_polytime {X : Type} {enc : X ↪ List Bool}
    {dst : X → ℕ} {src : X → List ℕ}
    (destination : ComputableInPolyTime dst enc encUnary)
    (sources : ComputableInPolyTime src enc (encList encNat)) :
    ComputableInPolyTime (fun x => scatterCopies (dst x) (src x)) enc (encList encGateCode) := by
  let item := encPair encNat encUnary
  let param := encPair enc item
  have p := ComputableInPolyTime.fst enc item
  have q := ComputableInPolyTime.snd enc item
  have d := destination.comp p
  have target := ComputableInPolyTime.unary_add' d q.snd'
  have control := ComputableInPolyTime.binary_min_unary' d q.fst'
  have nil : ComputableInPolyTime (fun _ : X × (ℕ × ℕ) => ([] : List ℕ)) param (encList encUnary) :=
    ComputableInPolyTime.const []
  have step : ComputableInPolyTime (fun p : X × (ℕ × ℕ) =>
      (false, dst p.1 + p.2.2, [min (dst p.1) p.2.1])) param encGateCode :=
    (ComputableInPolyTime.const false).prod
      (target.prod (ComputableInPolyTime.cons' control nil))
  have numbered := (ComputableTidilyInPolyTime.zipIdx encNat).comp sources.tidy
  exact (ComputableTidilyInPolyTime.mapWithInput numbered
    (f := fun x p => (false, dst x + p.2, [min (dst x) p.1])) step.tidy).computableInPolyTime

private theorem run_agrees_prefix {w W : ℕ} (wide : w ≤ W) {cs : List GateCode}
    (wf : GateCode.IsClassical w cs) (x : Fin w → Bool) (y : Fin W → Bool)
    (same : ∀ j < w, readBit x j = readBit y j) (j : ℕ) (hj : j < w) :
    readBit (GateCode.classicalRun cs x) j = readBit (GateCode.classicalRun cs y) j := by
  induction cs generalizing x y with
  | nil => simpa only [GateCode.classicalRun_nil] using same j hj
  | cons c rest ih =>
    obtain ⟨h, t, controls⟩ := c
    obtain ⟨eq, formed⟩ := wf _ (List.mem_cons_self ..)
    change h = false at eq
    subst h
    obtain ⟨_, _, inside⟩ := formed
    have tFits := inside t List.mem_cons_self
    have flags : controls.all (readBit x) = controls.all (readBit y) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      constructor
      · exact fun h i hi => (same i (inside i (List.mem_cons_of_mem _ hi))).symm.trans (h i hi)
      · exact fun h i hi => (same i (inside i (List.mem_cons_of_mem _ hi))).trans (h i hi)
    simp only [GateCode.classicalRun_cons]
    apply ih (fun g hg => wf g (List.mem_cons_of_mem _ hg))
    intro q hq
    simp only [GateCode.readBit_classicalStep, same q hq, tFits, tFits.trans_le wide, flags, and_true]

section Compiler

variable {X : Type} {enc : X ↪ List Bool} {inputs outputs : X → ℕ} {f : X × List Bool → List Bool}

/-- Put the native classical output on consecutive fresh wires at the end of
the block. The original computation and its private garbage stay below it. -/
@[expose] def ClassicalBlock.contiguous (B : ClassicalBlock enc inputs outputs f) (a : X) : List GateCode :=
  B.gates a ++ scatterCopies (B.width a) (B.wires a)

theorem ClassicalBlock.contiguous_polytime (B : ClassicalBlock enc inputs outputs f) :
    ComputableInPolyTime B.contiguous enc (encList encGateCode) :=
  ComputableInPolyTime.listAppend' B.gatesTime (scatterCopies_polytime B.widthTime B.wiresTime)

theorem ClassicalBlock.contiguous_classical (B : ClassicalBlock enc inputs outputs f) (a : X) :
    GateCode.IsClassical (B.width a + outputs a) (B.contiguous a) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨cl, wf⟩ := B.classical a g hg
    have wide : 0 + B.width a ≤ B.width a + outputs a := by
      rw [Nat.zero_add]
      exact Nat.le_add_right _ _
    have moved := wf.shift wide
    have unchanged : g.shift 0 = g := by rcases g with ⟨b,t,cs⟩; simp [GateCode.shift]
    exact ⟨cl, unchanged ▸ moved⟩
  · exact scatterCopies_classical (B.outputFits a) (by rw [B.outputLength a]) g hg

theorem ClassicalBlock.contiguous_correct (B : ClassicalBlock enc inputs outputs f) (a : X)
    (x : Fin (inputs a) → Bool) (j : Fin (outputs a)) :
    readBit (GateCode.classicalRun (B.contiguous a) (inputState (B.width a + outputs a) (List.ofFn x)))
      (B.width a + j.val) = (f (a, List.ofFn x)).getD j.val false := by
  let I := List.ofFn x
  let w := B.width a
  let W := w + outputs a
  have wide : w ≤ W := Nat.le_add_right _ _
  have iFit : I.length ≤ w := by simpa [I,w] using B.inputFits a
  have iFit' := iFit.trans wide
  let data := inputState W I
  let ran := GateCode.classicalRun (B.gates a) data
  have identical (q : ℕ) (_ : q < w) : readBit (inputState w I) q = readBit data q :=
    (readBit_inputState iFit q).trans (readBit_inputState iFit' q).symm
  have untouched : readBit ran (w + j.val) = false := by
    have noTarget (g : GateCode) (hg : g ∈ B.gates a) : g.2.1 ≠ w + j.val := by
      obtain ⟨c,t,cs⟩ := g
      obtain ⟨eq, formed⟩ := B.classical a _ hg
      change c = false at eq
      subst c
      have ht := formed.2.2 t (List.mem_cons_self ..)
      change t ≠ B.width a + j.val
      omega
    rw [GateCode.readBit_classicalRun_of_forall_ne noTarget, readBit_inputState iFit',
      List.getD_eq_default _ _ (iFit.trans (Nat.le_add_right _ _))]
  have wi : ((B.wires a).getD j.val 0) < w := by
    have valid : j.val < (B.wires a).length := (B.outputLength a).symm ▸ j.isLt
    rw [List.getD_eq_getElem _ _ valid]
    exact B.outputFits a _ (List.getElem_mem valid)
  rw [ClassicalBlock.contiguous, GateCode.classicalRun_append]
  change readBit (GateCode.classicalRun (scatterCopies w (B.wires a)) ran) (w + j.val) = _
  rw [scatterCopies_run (B.outputFits a) (show w + (B.wires a).length ≤ W by simp [B.outputLength, W, w]),
    untouched]
  have slot : w ≤ w + j.val ∧ w + j.val < w + (B.wires a).length := by
    rw [B.outputLength a]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩
  rw [ite_eq_left slot, Bool.false_xor, Nat.add_sub_cancel_left]
  rw [← run_agrees_prefix wide (B.classical a) (inputState w I) data identical _ wi]
  exact B.correct a x j

end Compiler

end EchoOT.NativeImplementation
