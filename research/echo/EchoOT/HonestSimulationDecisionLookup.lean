module

public import EchoOT.HonestSimulationDecisionSlots
public import EchoOT.NativeImplementationOracle

/-!
# A native coherent slot for a private trusted lookup

The address is loaded from the observer's private register. Two native
calls implement the lookup on a separately designated accumulator and
restore the whole physical oracle prefix. The selector controls whether the
answer is included. No measurement of the private workspace is required.
-/

public section

namespace EchoOT.HonestSimulation.Decision

open NativeImplementation Cslib.Quantum Turing.MultiTapeTM
open scoped BigOperators

@[expose] def lookupSlot (addr response src dst enabled : ℕ) : OracleCircuit :=
  let move := classicalInstructions (copyCodes src 0 addr)
  move ++ conditionalQuery addr response enabled dst ++ move

@[simp] theorem lookupSlot_queries (addr response src dst enabled : ℕ) :
    (lookupSlot addr response src dst enabled).queryCount = 2 := by
  simp [lookupSlot, OracleCircuit.queryCount_append]

@[simp] theorem lookupSlot_length (addr response src dst enabled : ℕ) :
    (lookupSlot addr response src dst enabled).length = 2 * addr + 2 * response + 2 := by
  simp [lookupSlot, classicalInstructions]
  omega

theorem lookupSlot_polytime {X : Type} {enc : X ↪ List Bool}
    {addr response src dst enabled : X → ℕ}
    (aTime : ComputableInPolyTime addr enc encUnary)
    (bTime : ComputableInPolyTime response enc encUnary)
    (sTime : ComputableInPolyTime src enc encUnary)
    (dTime : ComputableInPolyTime dst enc encUnary)
    (eTime : ComputableInPolyTime enabled enc encUnary) :
    ComputableInPolyTime (fun x => lookupSlot (addr x) (response x) (src x) (dst x) (enabled x))
      enc (encList encOracleGateCode) := by
  have move := classicalInstructions_polytime.comp (copyCodes_polytime sTime (ComputableInPolyTime.const 0) aTime)
  have query := conditionalQuery_polytime aTime bTime eTime dTime
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' move query) move

theorem lookupSlot_wellFormed {w addr response src dst enabled : ℕ}
    (source : addr + response ≤ src) (target : src + addr ≤ dst)
    (control : dst + response ≤ enabled) (fits : enabled < w) :
    ∀ g ∈ lookupSlot addr response src dst enabled, g.WellFormed addr response w := by
  have move := copyCodes_classical (src := src) (dst := 0) (count := addr) (width := w)
    (Or.inr (by omega)) (by omega) (by omega)
  intro g h
  simp only [lookupSlot, List.mem_append] at h
  rcases h with (pre | core) | post
  · exact classicalInstructions_wellFormed move g pre
  · exact conditionalQuery_wellFormed (by omega) (by omega) control fits g core
  · exact classicalInstructions_wellFormed move g post

private theorem copyRead {w addr src : ℕ} (sep : addr ≤ src) (fit : addr ≤ w)
    (x : Fin w → Bool) (j : Fin w) :
    GateCode.classicalRun (copyCodes src 0 addr) x j =
      (x j ^^ if j.val < addr then readBit x (src + j.val) else false) := by
  have run := copyCodes_run (Or.inr (Nat.zero_add addr ▸ sep))
    (show 0 + addr ≤ w by omega) x j.val
  simpa only [readBit_fin, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero] using run

/-- The fixed lookup circuit computes exactly one reversible partial update
on each basis vector. By linearity the invariant applies with coherent
private addresses and entanglement with arbitrary outside registers. -/
theorem lookupSlot_eval_ket {w addr response src dst enabled : ℕ}
    (source : addr + response ≤ src) (target : src + addr ≤ dst)
    (control : dst + response ≤ enabled) (fits : enabled < w)
    (H : (Fin addr → Bool) → Fin response → Bool)
    (x : Fin w → Bool) (clear : ∀ j : Fin w, j.val < addr → x j = false) :
    Circuit.eval (OracleCircuit.toCircuit w H (lookupSlot addr response src dst enabled)) (ket x) =
      ket (fun j => x j ^^ if inTarget : dst ≤ j.val ∧ j.val < dst + response then
        x ⟨enabled, fits⟩ &&
          H (fun i : Fin addr => x ⟨src + i.val, by omega⟩) ⟨j.val - dst, by omega⟩
        else false) := by
  let move := copyCodes src 0 addr
  let y := GateCode.classicalRun move x
  have m (v : Fin w → Bool) : Circuit.eval (OracleCircuit.toCircuit w H (classicalInstructions move)) (ket v) =
      ket (GateCode.classicalRun move v) := by
    rw [classicalInstructions_semantics]
    exact Circuit.eval_ofCodes_ket (copyCodes_classical (Or.inr (by omega)) (by omega) (by omega)) v
  have selected : y ⟨enabled, fits⟩ = x ⟨enabled, fits⟩ := by
    simp [y, move, copyRead (show addr ≤ src by omega) (show addr ≤ w by omega),
      show ¬ enabled < addr by omega]
  have address (i : Fin addr) :
      y ⟨i.val, by omega⟩ = x ⟨src+i.val, by omega⟩ := by
    have index : i.val < w := by omega
    have original : x ⟨i.val, index⟩ = false := clear _ i.isLt
    simp only [y, move, copyRead (show addr ≤ src by omega) (show addr ≤ w by omega),
      i.isLt, ite_true, original, Bool.false_xor, readBit_of_lt _ (show src+i.val < w by omega)]
  unfold lookupSlot
  rw [OracleCircuit.toCircuit_append, Circuit.eval_append, OracleCircuit.toCircuit_append, Circuit.eval_append]
  rw [m x, conditionalQuery_eval_ket (by omega) (by omega) control fits, m]
  congr 1
  funext j
  change GateCode.classicalRun move (fun j => y j ^^ if inTarget : dst ≤ j.val ∧ j.val < dst + response then
    y ⟨enabled, fits⟩ && H (fun i : Fin addr => y ⟨i.val, by omega⟩) ⟨j.val - dst, by omega⟩
    else false) j = _
  simp only [selected, address]
  let v (j : Fin w) := y j ^^ if t : dst ≤ j.val ∧ j.val < dst + response then
    x ⟨enabled, fits⟩ &&
      H (fun i : Fin addr => x ⟨src + i.val, by omega⟩) ⟨j.val - dst, by omega⟩ else false
  change GateCode.classicalRun move v j =
    (x j ^^ if t : dst ≤ j.val ∧ j.val < dst + response then
      x ⟨enabled, fits⟩ &&
        H (fun i : Fin addr => x ⟨src + i.val, by omega⟩) ⟨j.val - dst, by omega⟩ else false)
  rw [show GateCode.classicalRun move v j = _ from copyRead (by omega) (by omega) v j]
  by_cases bus : j.val < addr
  · have outside : ¬ (dst ≤ j.val ∧ j.val < dst + response) := by omega
    have srcIndex : src + j.val < w := by omega
    have srcOutside : ¬ (dst ≤ src + j.val ∧ src + j.val < dst + response) := by omega
    have prefixOutside : ¬ src + j.val < addr := by omega
    simp only [bus, ite_true, v, dite_eq_right outside, readBit_of_lt _ srcIndex,
      dite_eq_right srcOutside, Bool.xor_false]
    simp only [y, move, copyRead (show addr ≤ src by omega) (show addr ≤ w by omega),
      bus, ite_true, prefixOutside, ite_false, Bool.xor_false, readBit_of_lt _ srcIndex]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · simp only [bus, ite_false, v, Bool.xor_false, y, move,
      copyRead (show addr ≤ src by omega) (show addr ≤ w by omega)]


/-- The same lookup preserves arbitrary entanglement. Only workspace basis
labels that violate the clean address-prefix invariant have zero amplitude. -/
theorem lookupSlot_eval {w addr response src dst enabled : ℕ}
    (source : addr + response ≤ src) (target : src + addr ≤ dst)
    (control : dst + response ≤ enabled) (fits : enabled < w)
    (H : (Fin addr → Bool) → Fin response → Bool)
    (ψ : Qubits w)
    (clear : ∀ x : Fin w → Bool, (∃ j : Fin w, j.val < addr ∧ x j = true) → ψ.ofLp x = 0) :
    Circuit.eval (OracleCircuit.toCircuit w H (lookupSlot addr response src dst enabled)) ψ =
      ∑ x : Fin w → Bool, ψ.ofLp x • ket (fun j => x j ^^
        if inTarget : dst ≤ j.val ∧ j.val < dst + response then
          x ⟨enabled, fits⟩ &&
            H (fun i : Fin addr => x ⟨src + i.val, by omega⟩) ⟨j.val - dst, by omega⟩
        else false) := by
  classical
  conv_lhs => rw [← sum_smul_ket ψ, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul]
  by_cases dirty : ∃ j : Fin w, j.val < addr ∧ x j = true
  · simp only [clear x dirty, zero_smul]
  · apply congrArg (ψ.ofLp x • ·)
    apply lookupSlot_eval_ket source target control fits
    intro j hj
    cases h : x j with
    | false => rfl
    | true => exact False.elim (dirty ⟨j,hj,h⟩)

end EchoOT.HonestSimulation.Decision
