module

public import EchoOT.NativeImplementationCopy

/-!
# Routing gates on a classical selector

Conditional swaps are generated as three Toffoli gates. A Hadamard can then
be routed onto either of two wires by swapping before and after the
unconditional Hadamard. On each classical selector history this runs the
chosen gate exactly.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum Turing.MultiTapeTM

/-- Swap the two wires when the selector is one. -/
@[expose] def controlledSwap (selector left right : ℕ) : List GateCode :=
  [(false, left, [selector, right]), (false, right, [selector, left]),
    (false, left, [selector, right])]

theorem controlledSwap_classical {width : ℕ} (c a b : Fin width)
    (ca : c ≠ a) (cb : c ≠ b) (ab : a ≠ b) :
    GateCode.IsClassical width (controlledSwap c.val a.val b.val) := by
  have hca : c.val ≠ a.val := fun h => ca (Fin.ext h)
  have hcb : c.val ≠ b.val := fun h => cb (Fin.ext h)
  have hab : a.val ≠ b.val := fun h => ab (Fin.ext h)
  intro g h
  simp only [controlledSwap, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · simp [GateCode.WellFormed, hcb, hab, Ne.symm hca, a.isLt, b.isLt, c.isLt]
  · simp [GateCode.WellFormed, hca, Ne.symm hcb, Ne.symm hab, a.isLt, b.isLt, c.isLt]
  · simp [GateCode.WellFormed, hcb, hab, Ne.symm hca, a.isLt, b.isLt, c.isLt]

theorem controlledSwap_run {width : ℕ} (c a b : Fin width)
    (ca : c ≠ a) (cb : c ≠ b) (ab : a ≠ b) (x : Fin width → Bool) :
    GateCode.classicalRun (controlledSwap c.val a.val b.val) x =
      if x c then x ∘ Equiv.swap a b else x := by
  have hca : c.val ≠ a.val := fun h => ca (Fin.ext h)
  have hcb : c.val ≠ b.val := fun h => cb (Fin.ext h)
  have hab : a.val ≠ b.val := fun h => ab (Fin.ext h)
  funext j
  rw [← readBit_fin (GateCode.classicalRun (controlledSwap c.val a.val b.val) x) j]
  simp only [controlledSwap, GateCode.classicalRun_cons, GateCode.classicalRun_nil,
    GateCode.readBit_classicalStep, List.all_cons, List.all_nil, Bool.and_true,
    a.isLt, b.isLt, and_true, hca, hcb, Ne.symm hab, decide_false, Bool.false_and,
    Bool.xor_false]
  simp only [readBit_fin]
  by_cases ja : j = a
  · subst j
    cases h₀ : x c <;> cases h₁ : x a <;> cases h₂ : x b <;> simp_all
  · by_cases jb : j = b
    · subst j
      cases h₀ : x c <;> cases h₁ : x a <;> cases h₂ : x b <;> simp_all [Ne.symm hab]
    · have hja : j.val ≠ a.val := fun h => ja (Fin.ext h)
      have hjb : j.val ≠ b.val := fun h => jb (Fin.ext h)
      cases x c <;> simp [hja, hjb, Equiv.swap_apply_of_ne_of_ne ja jb]

theorem controlledSwap_polytime {X : Type} {enc : X ↪ List Bool} {c a b : X → ℕ}
    (cTime : ComputableInPolyTime c enc encUnary)
    (aTime : ComputableInPolyTime a enc encUnary)
    (bTime : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => controlledSwap (c x) (a x) (b x)) enc (encList encGateCode) := by
  unfold controlledSwap
  fun_prop

/-- A selector value of one routes the unconditional Hadamard to the second wire. -/
@[expose] def dispatchHadamard (c a b : ℕ) : List GateCode :=
  controlledSwap c a b ++ [(true, a, [])] ++ controlledSwap c a b

@[simp] theorem dispatchHadamard_length (c a b : ℕ) : (dispatchHadamard c a b).length = 7 := rfl

theorem dispatchHadamard_polytime {X : Type} {enc : X ↪ List Bool} {c a b : X → ℕ}
    (cTime : ComputableInPolyTime c enc encUnary)
    (aTime : ComputableInPolyTime a enc encUnary)
    (bTime : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => dispatchHadamard (c x) (a x) (b x)) enc
      (encList encGateCode) := by
  have route := controlledSwap_polytime cTime aTime bTime
  unfold dispatchHadamard
  fun_prop

private theorem hadamard_eval_ket {width : ℕ} (a : Fin width) (x : Fin width → Bool) :
    Circuit.eval (Circuit.ofCodes width [(true, a.val, [])]) (ket x) =
      ∑ v : Bool, ((if x a && v then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) •
        ket (Function.update x a v) := by
  have formed : GateCode.WellFormed width (true, a.val, []) := ⟨a.isLt, rfl⟩
  obtain ⟨g, eq⟩ := Option.isSome_iff_exists.mp
    (GateCode.isSome_toPlacedGate?_iff.mpr formed)
  have codes : Circuit.ofCodes width [(true, a.val, [])] = [g] := by simp [Circuit.ofCodes, eq]
  rw [codes, Circuit.eval_cons, Circuit.eval_nil]
  exact GateCode.eval_toPlacedGate_hadamard_ket eq a.isLt x

/-- One fixed native code routes Hadamard according to the classical selector.
The selector itself is preserved. The second target can be an expendable wire
outside the simulated workspace. -/
theorem dispatchHadamard_eval_ket {width : ℕ} (c a b : Fin width)
    (ca : c ≠ a) (cb : c ≠ b) (ab : a ≠ b) (x : Fin width → Bool) :
    Circuit.eval (Circuit.ofCodes width (dispatchHadamard c.val a.val b.val)) (ket x) =
      Circuit.eval (Circuit.ofCodes width [(true, (if x c then b else a).val, [])]) (ket x) := by
  let σ := Equiv.swap a b
  let r : (Fin width → Bool) → (Fin width → Bool) :=
    GateCode.classicalRun (controlledSwap c.val a.val b.val)
  have swap := controlledSwap_run c a b ca cb ab
  have exec (y : Fin width → Bool) :
      Circuit.eval (Circuit.ofCodes width (controlledSwap c.val a.val b.val)) (ket y) =
        ket (r y) := Circuit.eval_ofCodes_ket (controlledSwap_classical c a b ca cb ab) y
  have output (v : Bool) :
      r (Function.update (r x) a v) = Function.update x (if x c then b else a) v := by
    by_cases h : x c = true
    · have rs : r x = x ∘ σ := by simpa [h] using swap x
      have keep : Function.update (r x) a v c = true := by
        rw [Function.update_of_ne ca, rs, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ca cb, h]
      rw [show r (Function.update (r x) a v) = _ from swap _,
        ite_eq_left keep, ite_eq_left h, rs]
      funext j
      by_cases j_b : j = b
      · subst j
        simp [σ]
      · have hj : σ j ≠ a := by
          intro eq
          apply j_b
          apply σ.injective
          simpa [σ, ab] using eq
        change Function.update (x ∘ σ) a v (σ j) = Function.update x b v j
        rw [Function.update_of_ne hj, Function.update_of_ne j_b]
        simp [σ]
    · have rs : r x = x := by simpa [h] using swap x
      have keep : ¬ Function.update (r x) a v c = true := by
        rw [Function.update_of_ne ca, rs]
        exact h
      rw [show r (Function.update (r x) a v) = _ from swap _,
        ite_eq_right keep, ite_eq_right h, rs]
  have sign : r x a = x (if x c then b else a) := by
    change GateCode.classicalRun (controlledSwap c.val a.val b.val) x a = _
    rw [swap x]
    by_cases h : x c = true <;> simp [h]
  simp only [dispatchHadamard, Circuit.ofCodes_append, Circuit.eval_append, exec, hadamard_eval_ket,
    map_sum, map_smul, output, sign]

/-- Every amplitude in a fixed selector slice undergoes exactly the
chosen native Hadamard. This includes arbitrary quantum inputs in that slice. -/
theorem dispatchHadamard_eval_slice {width : ℕ} (c a b : Fin width)
    (ca : c ≠ a) (cb : c ≠ b) (ab : a ≠ b) (selected : Bool) (ψ : Qubits width)
    (support : ∀ x : Fin width → Bool, x c ≠ selected → ψ.ofLp x = 0) :
    Circuit.eval (Circuit.ofCodes width (dispatchHadamard c.val a.val b.val)) ψ =
      Circuit.eval (Circuit.ofCodes width [(true, (if selected then b else a).val, [])]) ψ := by
  conv_lhs => rw [← sum_smul_ket ψ, map_sum]
  conv_rhs => rw [← sum_smul_ket ψ, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases same : x c = selected
  · simp only [map_smul, dispatchHadamard_eval_ket c a b ca cb ab, same]
  · simp only [support x same, zero_smul, map_zero]

/-- The inactive Hadamard only produces a fresh independent fair bit on
the dummy wire. The live quantum register is the same on both branches. -/
theorem dispatchHadamard_dummy {width live : ℕ} (c a b : Fin width)
    (ca : c ≠ a) (cb : c ≠ b) (ab : a ≠ b) (wires : Fin live ↪ Fin width)
    (x : Fin width → Bool) (selectorOutside : ∀ i, wires i ≠ c)
    (dummyOutside : ∀ i, wires i ≠ b) (selector : x c = true) (clean : x b = false)
    (ψ : Qubits live) :
    Circuit.eval (Circuit.ofCodes width (dispatchHadamard c.val a.val b.val))
      (embedState wires x ψ) =
      ∑ v : Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        embedState wires (Function.update x b v) ψ := by
  classical
  have updateGlue (z : Fin live → Bool) (v : Bool) :
      Function.update (glue wires z x) b v = glue wires z (Function.update x b v) := by
    funext j
    by_cases atWire : ∃ i, wires i = j
    · obtain ⟨i, rfl⟩ := atWire
      rw [Function.update_of_ne (dummyOutside i), glue_apply_emb, glue_apply_emb]
    · have outside (i : Fin live) : wires i ≠ j := fun h => atWire ⟨i, h⟩
      by_cases atDummy : j = b
      · subst j
        rw [Function.update_self, glue_of_not _ _ _ dummyOutside, Function.update_self]
      · rw [Function.update_of_ne atDummy, glue_of_not _ _ _ outside, glue_of_not _ _ _ outside,
          Function.update_of_ne atDummy]
  have active (z : Fin live → Bool) :
      Circuit.eval (Circuit.ofCodes width (dispatchHadamard c.val a.val b.val))
        (ket (glue wires z x)) =
        ∑ v : Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          ket (glue wires z (Function.update x b v)) := by
    have sc : glue wires z x c = true := (glue_of_not _ _ _ selectorOutside).trans selector
    have dc : glue wires z x b = false := (glue_of_not _ _ _ dummyOutside).trans clean
    rw [dispatchHadamard_eval_ket c a b ca cb ab]
    simp only [sc, ite_true, hadamard_eval_ket, dc, Bool.false_and, Bool.false_eq_true, ite_false,
      one_mul, updateGlue]
  simp only [embedState_eq_sum, map_sum, map_smul, active, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

end EchoOT.NativeImplementation
