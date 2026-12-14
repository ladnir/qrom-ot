module

public import EchoOT.NativeImplementation
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Native copying of a measured result

The simulator stores a copy of the adversary's classical output before the
wrapper's own command is measured. CNOTs target clean wires in its retained
workspace. The operation works on coherent inputs and costs one gate per bit.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum Turing.MultiTapeTM

/-- Copy bits by XOR between two contiguous disjoint blocks. -/
@[expose] def copyCodes (src dst count : ℕ) : List GateCode :=
  (List.range count).map fun i => (false, dst + i, [src + i])

@[simp] theorem copyCodes_length (src dst count : ℕ) :
    (copyCodes src dst count).length = count := by simp [copyCodes]

theorem copyCodes_classical {src dst count width : ℕ} (disjoint : src + count ≤ dst ∨ dst + count ≤ src)
    (sourceFits : src + count ≤ width)
    (fits : dst + count ≤ width) : GateCode.IsClassical width (copyCodes src dst count) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi' : i < count := List.mem_range.mp hi
  have different : dst ≠ src := by omega
  have dstFits : dst + i < width := by omega
  have srcFits : src + i < width := by omega
  simp [GateCode.WellFormed, different, dstFits, srcFits]

theorem copyCodes_run {width src dst count : ℕ} (disjoint : src + count ≤ dst ∨ dst + count ≤ src)
    (fits : dst + count ≤ width) (x : Fin width → Bool) (j : ℕ) :
    readBit (GateCode.classicalRun (copyCodes src dst count) x) j =
      (readBit x j ^^
        if dst ≤ j ∧ j < dst + count then readBit x (src + (j - dst)) else false) := by
  induction count generalizing j with
  | zero =>
    have none : ¬ (dst ≤ j ∧ j < dst + 0) := by omega
    simp only [copyCodes, List.range_zero, List.map_nil, GateCode.classicalRun, List.foldl_nil,
      ite_eq_right none, Bool.xor_false]
  | succ count ih =>
    have prevDisjoint : src + count ≤ dst ∨ dst + count ≤ src := by omega
    have prevFits : dst + count ≤ width := by omega
    have newFits : dst + count < width := by omega
    have codes : copyCodes src dst (count + 1) =
        copyCodes src dst count ++ [(false, dst + count, [src + count])] := by
      simp [copyCodes, List.range_succ]
    rw [codes, GateCode.classicalRun_append]
    change readBit (GateCode.classicalStep (false, dst + count, [src + count])
      (GateCode.classicalRun (copyCodes src dst count) x)) j = _
    simp only [GateCode.readBit_classicalStep, List.all_cons, List.all_nil, Bool.and_true]
    rw [ih prevDisjoint prevFits, ih prevDisjoint prevFits]
    have notControl : ¬ (dst ≤ src + count ∧ src + count < dst + count) := by omega
    by_cases atNew : j = dst + count
    · subst j
      have before : ¬ (dst ≤ dst + count ∧ dst + count < dst + count) := by omega
      have after : dst ≤ dst + count ∧ dst + count < dst + (count + 1) := by omega
      simp only [ite_eq_right before, ite_eq_right notControl,
        ite_eq_left after, Bool.xor_false, newFits, true_and, eq_self, decide_true,
        Bool.true_and, Nat.add_sub_cancel_left]
    · have old : (dst ≤ j ∧ j < dst + (count + 1)) ↔ dst ≤ j ∧ j < dst + count := by omega
      simp [atNew, old]

/-- Native interpretation on each basis input. By linearity this also certifies
the isometric operation on coherent inputs entangled with a reference. -/
theorem copyCodes_eval_ket {width src dst count : ℕ} (disjoint : src + count ≤ dst ∨ dst + count ≤ src)
    (sourceFits : src + count ≤ width)
    (fits : dst + count ≤ width) (x : Fin width → Bool) :
    Circuit.eval (Circuit.ofCodes width (copyCodes src dst count)) (ket x) =
      ket (fun j => x j ^^
        if dst ≤ j.val ∧ j.val < dst + count then
          readBit x (src + (j.val - dst)) else false) := by
  rw [Circuit.eval_ofCodes_ket (copyCodes_classical disjoint sourceFits fits)]
  congr 1
  funext j
  simpa only [readBit_fin] using copyCodes_run disjoint fits x j.val

theorem copyCodes_polytime {X : Type} {enc : X ↪ List Bool} {src dst count : X → ℕ}
    (srcTime : ComputableInPolyTime src enc encUnary)
    (dstTime : ComputableInPolyTime dst enc encUnary)
    (countTime : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime (fun x => copyCodes (src x) (dst x) (count x)) enc (encList encGateCode) := by
  unfold copyCodes
  fun_prop

/-- A reversible move between two equal-length registers. It can erase the
first block by exchanging it with a fresh zero block, while retaining its
original data in the second block. -/
@[expose] def swapBlocks (a b count : ℕ) : List GateCode :=
  copyCodes a b count ++ copyCodes b a count ++ copyCodes a b count

@[simp] theorem swapBlocks_length (a b count : ℕ) : (swapBlocks a b count).length = 3 * count := by
  simp [swapBlocks]
  omega

theorem swapBlocks_classical {a b count width : ℕ} (separate : a + count ≤ b)
    (fits : b + count ≤ width) : GateCode.IsClassical width (swapBlocks a b count) := by
  have leftFits : a + count ≤ width := by omega
  intro g hg
  simp only [swapBlocks, List.mem_append] at hg
  rcases hg with (h | h) | h
  · exact copyCodes_classical (Or.inl separate) leftFits fits g h
  · exact copyCodes_classical (Or.inr separate) fits leftFits g h
  · exact copyCodes_classical (Or.inl separate) leftFits fits g h

theorem swapBlocks_run {width a b count : ℕ} (separate : a + count ≤ b)
    (fits : b + count ≤ width) (x : Fin width → Bool) (j : ℕ) :
    readBit (GateCode.classicalRun (swapBlocks a b count) x) j =
      if a ≤ j ∧ j < a + count then readBit x (b + (j - a))
      else if b ≤ j ∧ j < b + count then readBit x (a + (j - b))
      else readBit x j := by
  let u := GateCode.classicalRun (copyCodes a b count) x
  let v := GateCode.classicalRun (copyCodes b a count) u
  have aFits : a + count ≤ width := by omega
  have left (i : ℕ) (hi : i < count) :
      readBit v (a+i) = readBit x (b+i) := by
    have ua : ¬(b ≤ a + i ∧ a + i < b + count) := by omega
    have ub : b ≤ b + i ∧ b + i < b + count := by omega
    have va : a ≤ a + i ∧ a + i < a + count := by omega
    rw [copyCodes_run (Or.inr separate) aFits, ite_eq_left va, Nat.add_sub_cancel_left]
    rw [show readBit u (a + i) = readBit x (a + i) by
      rw [copyCodes_run (Or.inl separate) fits, ite_eq_right ua, Bool.xor_false]]
    rw [show readBit u (b + i) = (readBit x (b+i) ^^ readBit x (a+i)) by
      rw [copyCodes_run (Or.inl separate) fits, ite_eq_left ub, Nat.add_sub_cancel_left]]
    cases readBit x (a+i) <;> cases readBit x (b+i) <;> rfl
  have beforeRight (i : ℕ) (hi : i < count) :
      readBit v (b+i) = (readBit x (b+i) ^^ readBit x (a+i)) := by
    have na : ¬(a ≤ b + i ∧ b + i < a + count) := by omega
    have ub : b ≤ b + i ∧ b + i < b + count := by omega
    rw [copyCodes_run (Or.inr separate) aFits, ite_eq_right na, Bool.xor_false]
    rw [copyCodes_run (Or.inl separate) fits, ite_eq_left ub, Nat.add_sub_cancel_left]
  rw [swapBlocks, GateCode.classicalRun_append, GateCode.classicalRun_append]
  change readBit (GateCode.classicalRun (copyCodes a b count) v) j = _
  rw [copyCodes_run (Or.inl separate) fits]
  by_cases inLeft : a ≤ j ∧ j < a + count
  · have noRight : ¬(b ≤ j ∧ j < b + count) := by omega
    let i := j - a
    have hi : i < count := by dsimp [i]; omega
    have label : j = a + i := by dsimp [i]; omega
    rw [ite_eq_left inLeft, ite_eq_right noRight, Bool.xor_false]
    rw [label, Nat.add_sub_cancel_left]
    exact left i hi
  · rw [ite_eq_right inLeft]
    by_cases inRight : b ≤ j ∧ j < b + count
    · let i := j - b
      have hi : i < count := by dsimp [i]; omega
      have label : j = b + i := by dsimp [i]; omega
      have known : readBit v j = (readBit x j ^^ readBit x (a+i)) := by rw [label]; exact beforeRight i hi
      rw [ite_eq_left inRight, ite_eq_left inRight, known, left i hi, ← label]
      change ((readBit x j ^^ readBit x (a+i)) ^^ readBit x j) = readBit x (a+i)
      cases readBit x j <;> cases readBit x (a+i) <;> rfl
    · rw [ite_eq_right inRight, ite_eq_right inRight, Bool.xor_false]
      rw [copyCodes_run (Or.inr separate) aFits, ite_eq_right inLeft, Bool.xor_false,
        copyCodes_run (Or.inl separate) fits, ite_eq_right inRight, Bool.xor_false]

theorem swapBlocks_polytime {X : Type} {enc : X ↪ List Bool} {a b count : X → ℕ}
    (aTime : ComputableInPolyTime a enc encUnary)
    (bTime : ComputableInPolyTime b enc encUnary)
    (countTime : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime (fun x => swapBlocks (a x) (b x) (count x)) enc (encList encGateCode) := by
  have forward := copyCodes_polytime aTime bTime countTime
  have back := copyCodes_polytime bTime aTime countTime
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' forward back) forward

end EchoOT.NativeImplementation
