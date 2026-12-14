module

public import EchoOT.NativeImplementationPadding
public import CslibFrontier.Computability.Circuit.Quantum.Controlled

/-!
# Moving a native controller's private register

The stored selector controls a reversible block exchange. The same gate
sequence moves an arbitrary retained quantum state into the selected layout.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum Turing.MultiTapeTM

@[expose] def guardedSwapBlocks (sel a b count : ℕ) : List GateCode :=
  (swapBlocks a b count).map (GateCode.addControl sel)

@[simp] theorem guardedSwapBlocks_length (sel a b count : ℕ) :
    (guardedSwapBlocks sel a b count).length = 3 * count := by
  simp [guardedSwapBlocks]

theorem guardedSwapBlocks_polytime {X : Type} {enc : X ↪ List Bool}
    {sel a b count : X → ℕ}
    (sTime : ComputableInPolyTime sel enc encUnary)
    (aTime : ComputableInPolyTime a enc encUnary)
    (bTime : ComputableInPolyTime b enc encUnary)
    (countTime : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime (fun x => guardedSwapBlocks (sel x) (a x) (b x) (count x))
      enc (encList encGateCode) := by
  have g := swapBlocks_polytime aTime bTime countTime
  have addTime : ComputableInPolyTime (fun p : X × GateCode => p.2.addControl (sel p.1))
      (encPair enc encGateCode) encGateCode := by
    unfold GateCode.addControl encGateCode
    fun_prop
  exact (ComputableTidilyInPolyTime.mapWithInput g.tidy addTime.tidy).computableInPolyTime

private theorem copyControlled {width sel a b count : ℕ}
    (sep : a + count ≤ b ∨ b + count ≤ a) (aFits : a + count ≤ width)
    (bFits : b + count ≤ width) (selFits : sel < width)
    (no : ∀ i < count, sel ≠ a+i ∧ sel ≠ b+i) :
    GateCode.IsClassical width ((copyCodes a b count).map (GateCode.addControl sel)) := by
  intro g hg
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
  have ix := List.mem_range.mp hi
  have src : a + i < width := by omega
  have dst : b + i < width := by omega
  have ne : b ≠ a := by omega
  simp [GateCode.WellFormed, GateCode.addControl, selFits, src, dst, ne, (no i ix).1, (no i ix).2.symm]

theorem guardedSwapBlocks_classical {width sel a b count : ℕ} (separate : a + count ≤ b)
    (fits : b + count ≤ width) (selFits : sel < width)
    (outside : ∀ i < count, sel ≠ a + i ∧ sel ≠ b + i) :
    GateCode.IsClassical width (guardedSwapBlocks sel a b count) := by
  have left : a + count ≤ width := by omega
  intro g hg
  simp only [guardedSwapBlocks, swapBlocks, List.map_append, List.mem_append] at hg
  rcases hg with (h | h) | h
  · exact copyControlled (Or.inl separate) left fits selFits outside g h
  · exact copyControlled (Or.inr separate) fits left selFits (fun i hi => (outside i hi).symm) g h
  · exact copyControlled (Or.inl separate) left fits selFits outside g h

/-- Native conditional block exchange, including on entangled inputs. -/
theorem guardedSwapBlocks_controlled {width a b count : ℕ} (sel : Fin width)
    (separate : a + count ≤ b) (fits : b + count ≤ width)
    (outside : ∀ i < count, sel.val ≠ a + i ∧ sel.val ≠ b + i) :
    Circuit.IsControlled sel
      (Circuit.ofCodes width (guardedSwapBlocks sel.val a b count))
      (Circuit.ofCodes width (swapBlocks a b count)) :=
  Circuit.isControlled_addControl (guardedSwapBlocks_classical separate fits sel.isLt outside)

theorem guardedSwapBlocks_eval_ket {width a b count : ℕ} (sel : Fin width)
    (separate : a + count ≤ b) (fits : b + count ≤ width)
    (outside : ∀ i < count, sel.val ≠ a + i ∧ sel.val ≠ b + i) (x : Fin width → Bool) :
    Circuit.eval (Circuit.ofCodes width (guardedSwapBlocks sel.val a b count)) (ket x) =
      if x sel then Circuit.eval (Circuit.ofCodes width (swapBlocks a b count)) (ket x)
      else ket x := by
  have project (b : Bool) :
      projOutcomes (fun y : Fin width → Bool => y sel = b) (ket x) =
        if x sel = b then ket x else 0 := by
    ext y
    by_cases eq : y = x
    · subst y
      by_cases bit : x sel = b <;> simp [projOutcomes_apply, bit]
    · by_cases bit : x sel = b <;> simp [projOutcomes_apply, ket_apply, bit, eq]
  rw [guardedSwapBlocks_controlled sel separate fits outside (ket x), project, project]
  cases x sel <;> simp

/-- Exchange the whole embedded state with the corresponding opposite block.
The same circuit transports every basis vector and therefore the entire
coherent state, with any untouched outside wires. -/
theorem swapBlocks_embed {width a b count : ℕ} (separate : a + count ≤ b)
    (fits : b + count ≤ width) (x : Fin width → Bool) (ψ : Qubits count) :
    let left := blockEmb a (separate.trans (Nat.le_trans (Nat.le_add_right _ _) fits))
    let right := blockEmb b fits
    let moved := GateCode.classicalRun (swapBlocks a b count) x
    Circuit.eval (Circuit.ofCodes width (swapBlocks a b count)) (embedState left x ψ) =
      embedState right moved ψ := by
  dsimp only
  let left := blockEmb a (show a + count ≤ width by omega)
  let right := blockEmb b fits
  let moved := GateCode.classicalRun (swapBlocks a b count) x
  change Circuit.eval (Circuit.ofCodes width (swapBlocks a b count)) (embedState left x ψ) =
    embedState right moved ψ
  apply Circuit.eval_ofCodes_embedState (swapBlocks_classical separate fits)
  intro z
  funext i
  rw [← readBit_fin (GateCode.classicalRun (swapBlocks a b count) (glue left z x)) i,
    swapBlocks_run separate fits]
  have leftRun (j : Fin width) (outside : ¬ (a ≤ j.val ∧ j.val < a + count)) :
      glue left z x j = x j := by
    change glue (blockEmb a _) z x j = x j
    rw [glue_blockEmb_apply, dite_eq_right outside]
  have outsideRight (j : Fin width) (outside : ¬ (b ≤ j.val ∧ j.val < b + count)) :
      glue right z moved j = moved j := by
    change glue (blockEmb b fits) z moved j = moved j
    rw [glue_blockEmb_apply, dite_eq_right outside]
  by_cases west : a ≤ i.val ∧ i.val < a + count
  · have east : ¬(b ≤ i.val ∧ i.val < b + count) := by omega
    have shift : b + (i.val - a) < width := by omega
    have outsideLeft : ¬ (a ≤ b + (i.val - a) ∧ b + (i.val - a) < a + count) := by omega
    rw [ite_eq_left west, readBit_of_lt _ shift, leftRun _ outsideLeft, outsideRight _ east]
    rw [← readBit_fin moved i, swapBlocks_run separate fits, ite_eq_left west, readBit_of_lt _ shift]
  · rw [ite_eq_right west]
    by_cases east : b ≤ i.val ∧ i.val < b + count
    · have shift : a + (i.val - b) < width := by omega
      rw [ite_eq_left east, readBit_of_lt _ shift]
      have pos : ⟨a + (i.val - b), shift⟩ = left ⟨i.val - b, by omega⟩ := by
        apply Fin.ext
        simp only [left, blockEmb_apply_val]
        omega
      rw [pos, glue_apply_emb]
      change _ = glue (blockEmb b fits) z moved i
      rw [glue_blockEmb_apply, dite_eq_left east]
    · rw [ite_eq_right east, readBit_fin, leftRun _ west, outsideRight _ east]
      rw [← readBit_fin moved i, swapBlocks_run separate fits,
        ite_eq_right west, ite_eq_right east, readBit_fin]

/-- Reverse the transfer, recovering the original embedded state exactly. -/
theorem swapBlocks_reverse_embed {width a b count : ℕ} (separate : a + count ≤ b)
    (fits : b + count ≤ width) (x : Fin width → Bool) (ψ : Qubits count) :
    let left := blockEmb a (separate.trans (Nat.le_trans (Nat.le_add_right _ _) fits))
    let right := blockEmb b fits
    let moved := GateCode.classicalRun (swapBlocks a b count) x
    Circuit.eval (Circuit.ofCodes width (swapBlocks a b count).reverse) (embedState right moved ψ) =
      embedState left x ψ := by
  dsimp only
  rw [← swapBlocks_embed separate fits x ψ]
  exact Circuit.eval_ofCodes_reverse (fun g h => (swapBlocks_classical separate fits g h).2) _

theorem swapBlocks_involutive {width a b count : ℕ} (separate : a + count ≤ b)
    (fits : b + count ≤ width) :
    Function.Involutive (GateCode.classicalRun (m := width) (swapBlocks a b count)) := by
  intro x
  funext j
  rw [← readBit_fin (GateCode.classicalRun (swapBlocks a b count)
    (GateCode.classicalRun (swapBlocks a b count) x)) j, swapBlocks_run separate fits]
  by_cases small : a ≤ j.val ∧ j.val < a + count
  · have mateLow : ¬ (a ≤ b + (j.val - a) ∧ b + (j.val - a) < a + count) := by omega
    have mateHigh : b ≤ b + (j.val - a) ∧ b + (j.val - a) < b + count := by omega
    rw [ite_eq_left small, swapBlocks_run separate fits, ite_eq_right mateLow, ite_eq_left mateHigh]
    rw [show a + (b + (j.val - a) - b) = j.val by omega, readBit_fin]
  · rw [ite_eq_right small]
    by_cases large : b ≤ j.val ∧ j.val < b + count
    · have mateLow : a ≤ a + (j.val - b) ∧ a + (j.val - b) < a + count := by omega
      rw [ite_eq_left large, swapBlocks_run separate fits, ite_eq_left mateLow]
      rw [show b + (a + (j.val - b) - a) = j.val by omega, readBit_fin]
    · rw [ite_eq_right large, swapBlocks_run separate fits, ite_eq_right small, ite_eq_right large,
        readBit_fin]

theorem swapBlocks_eval_involutive {width a b count : ℕ} (separate : a + count ≤ b)
    (fits : b + count ≤ width) :
    Function.Involutive (Circuit.eval (Circuit.ofCodes width (swapBlocks a b count))) := by
  intro ψ
  classical
  have expanded : ψ = ∑ x : Fin width → Bool, ψ.ofLp x • ket x := by
    ext x
    simp [ket_apply, smul_eq_mul, mul_ite]
  conv_lhs => rw [expanded]
  conv_rhs => rw [expanded]
  have wf := swapBlocks_classical separate fits
  simp only [map_sum, map_smul, Circuit.eval_ofCodes_ket wf]
  apply Finset.sum_congr rfl
  intro x _
  rw [swapBlocks_involutive separate fits x]

end EchoOT.NativeImplementation
