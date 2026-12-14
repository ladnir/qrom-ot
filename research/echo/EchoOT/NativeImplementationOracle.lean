module

public import EchoOT.NativeImplementationCircuit
public import CslibFrontier.Computability.Circuit.Quantum.Controlled

/-!
# Conditional native oracle slots

Two calls compute and erase the response accumulator. Conditional copies into
the live target before and between the calls cancel the old accumulator and
retain the oracle answer on enabled histories. The accumulator itself can be
arbitrary. The query address remains on the native prefix wires throughout.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum Turing.MultiTapeTM

@[expose] def controlledCopies (selector src dst count : ℕ) : List GateCode :=
  (copyCodes src dst count).map (GateCode.addControl selector)

theorem controlledCopies_classical {width selector src dst count : ℕ}
    (selectorFits : selector < width) (disjoint : src + count ≤ dst)
    (dstFits : dst + count ≤ width)
    (selectorOutside : selector < src ∨ dst + count ≤ selector ∨
      (src + count ≤ selector ∧ selector < dst)) :
    GateCode.IsClassical width (controlledCopies selector src dst count) := by
  intro g hg
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hk
  have hi' := List.mem_range.mp hi
  have source : src + i < width := by omega
  have target : dst + i < width := by omega
  have sc : selector ≠ src + i := by omega
  have dc : dst + i ≠ selector := by omega
  have different : dst ≠ src := by omega
  simp [GateCode.addControl, GateCode.WellFormed, sc, dc, different, source, target, selectorFits]

theorem controlledCopies_run {width selector src dst count : ℕ}
    (selectorFits : selector < width) (disjoint : src + count ≤ dst)
    (dstFits : dst + count ≤ width)
    (selectorOutside : selector < dst ∨ dst + count ≤ selector)
    (x : Fin width → Bool) :
    GateCode.classicalRun (controlledCopies selector src dst count) x =
      if readBit x selector then GateCode.classicalRun (copyCodes src dst count) x else x := by
  have preserve (k : ℕ) (hk : k ≤ count) :
      readBit (GateCode.classicalRun (copyCodes src dst k) x) selector = readBit x selector := by
    rw [copyCodes_run (Or.inl (by omega)) (by omega), ite_eq_right (by omega), Bool.xor_false]
  induction count with
  | zero => simp [controlledCopies, copyCodes, GateCode.classicalRun_nil]
  | succ count ih =>
    have step : copyCodes src dst (count + 1) =
        copyCodes src dst count ++ [(false, dst + count, [src + count])] := by
      simp [copyCodes, List.range_succ]
    rw [controlledCopies, step, List.map_append, GateCode.classicalRun_append,
      GateCode.classicalRun_append,
      show List.map (GateCode.addControl selector) (copyCodes src dst count) =
        controlledCopies selector src dst count from rfl]
    let gate : GateCode := (false, dst + count, [src + count])
    change GateCode.classicalStep (gate.addControl selector)
      (GateCode.classicalRun (controlledCopies selector src dst count) x) =
      if readBit x selector then
        GateCode.classicalStep gate (GateCode.classicalRun (copyCodes src dst count) x) else x
    rw [ih (by omega) (by omega) (by omega) (fun k hk => preserve k (by omega)),
      GateCode.classicalStep_addControl gate ⟨selector, selectorFits⟩]
    by_cases h : readBit x selector
    · have keep : GateCode.classicalRun (copyCodes src dst count) x ⟨selector, selectorFits⟩ = true := by
        rw [← readBit_fin (GateCode.classicalRun (copyCodes src dst count) x) ⟨selector, selectorFits⟩]
        exact (preserve count (by omega)).trans h
      simp only [h, ite_true, keep]
    · have keep : ¬ x ⟨selector, selectorFits⟩ = true := by
        rwa [← readBit_fin x ⟨selector, selectorFits⟩]
      simp only [ite_eq_right h, ite_eq_right keep]

theorem controlledCopies_polytime {X : Type} {enc : X ↪ List Bool}
    {sel src dst count : X → ℕ}
    (selTime : ComputableInPolyTime sel enc encUnary)
    (srcTime : ComputableInPolyTime src enc encUnary)
    (dstTime : ComputableInPolyTime dst enc encUnary)
    (countTime : ComputableInPolyTime count enc encUnary) :
    ComputableInPolyTime (fun x => controlledCopies (sel x) (src x) (dst x) (count x))
      enc (encList encGateCode) := by
  have copyTime := copyCodes_polytime srcTime dstTime countTime
  have addTime : ComputableInPolyTime (fun p : X × GateCode => p.2.addControl (sel p.1))
      (encPair enc encGateCode) encGateCode := by
    unfold GateCode.addControl encGateCode
    fun_prop
  exact (ComputableTidilyInPolyTime.mapWithInput copyTime.tidy addTime.tidy).computableInPolyTime

/-- The physical response register lies immediately after the address prefix.
The live target response sits outside that prefix. -/
@[expose] def conditionalQuery (addr response selector target : ℕ) : OracleCircuit :=
  let copy := classicalInstructions (controlledCopies selector addr target response)
  copy ++ [.query] ++ copy ++ [.query]

@[simp] theorem conditionalQuery_queries (addr response selector target : ℕ) :
    (conditionalQuery addr response selector target).queryCount = 2 := by
  have single : OracleCircuit.queryCount [OracleGateCode.query] = 1 := rfl
  simp only [conditionalQuery, OracleCircuit.queryCount_append, classicalInstructions_queries, single]

@[simp] theorem conditionalQuery_length (addr response selector target : ℕ) :
    (conditionalQuery addr response selector target).length = 2 * response + 2 := by
  simp [conditionalQuery, classicalInstructions, controlledCopies]
  omega

theorem conditionalQuery_wellFormed {width addr response selector target : ℕ}
    (separate : addr + response ≤ target) (fits : target + response ≤ width)
    (controlAfter : target + response ≤ selector) (controlFits : selector < width) :
    ∀ g ∈ conditionalQuery addr response selector target, g.WellFormed addr response width := by
  have classical := controlledCopies_classical controlFits separate fits (Or.inr (Or.inl controlAfter))
  intro g mem
  simp only [conditionalQuery, List.mem_append, List.mem_singleton] at mem
  rcases mem with ((h | h) | h) | h
  · exact classicalInstructions_wellFormed classical g h
  · subst g
    exact show addr + response ≤ width by omega
  · exact classicalInstructions_wellFormed classical g h
  · subst g
    exact show addr + response ≤ width by omega

theorem conditionalQuery_polytime {X : Type} {enc : X ↪ List Bool}
    {addr response sel target : X → ℕ}
    (addrTime : ComputableInPolyTime addr enc encUnary)
    (responseTime : ComputableInPolyTime response enc encUnary)
    (selTime : ComputableInPolyTime sel enc encUnary)
    (targetTime : ComputableInPolyTime target enc encUnary) :
    ComputableInPolyTime (fun x => conditionalQuery (addr x) (response x) (sel x) (target x))
      enc (encList encOracleGateCode) := by
  have copy := classicalInstructions_polytime.comp
    (controlledCopies_polytime selTime addrTime targetTime responseTime)
  have query : ComputableInPolyTime (fun _ : X => [OracleGateCode.query]) enc
      (encList encOracleGateCode) := ComputableInPolyTime.const _
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' copy query) copy) query

private def addressWire {a b w : ℕ} (fits : a + b ≤ w) (i : Fin a) : Fin w :=
  Fin.castLEEmb fits (Fin.castAdd b i)

private def responseWire {a b w : ℕ} (fits : a + b ≤ w) (i : Fin b) : Fin w :=
  Fin.castLEEmb fits (Fin.natAdd a i)

private noncomputable def queryLabel {a b w : ℕ} (fits : a + b ≤ w)
    (H : (Fin a → Bool) → Fin b → Bool) (x : Fin w → Bool) : Fin w → Bool :=
  let R := queryRegisters (a := a) (b := b) (Fin.castLEEmb fits)
  let (addr, response, rest) := R x
  R.symm (addr, response + H addr, rest)

private theorem queryLabel_address {a b w : ℕ} (fits : a + b ≤ w)
    (H : (Fin a → Bool) → Fin b → Bool) (x : Fin w → Bool) (i : Fin a) :
    queryLabel fits H x (addressWire fits i) = x (addressWire fits i) := by
  simp only [queryLabel, addressWire, queryRegisters_symm_query, queryRegisters_apply]

private theorem queryLabel_response {a b w : ℕ} (fits : a + b ≤ w)
    (H : (Fin a → Bool) → Fin b → Bool) (x : Fin w → Bool) (i : Fin b) :
    queryLabel fits H x (responseWire fits i) =
      (x (responseWire fits i) ^^ H (fun k => x (addressWire fits k)) i) := by
  simp only [queryLabel, responseWire, addressWire, queryRegisters_symm_response, queryRegisters_apply]
  rfl

private theorem queryLabel_outside {a b w : ℕ} (fits : a + b ≤ w)
    (H : (Fin a → Bool) → Fin b → Bool) (x : Fin w → Bool)
    (j : Fin w) (outside : a + b ≤ j.val) : queryLabel fits H x j = x j := by
  have none : ¬ ∃ i, Fin.castLEEmb fits i = j := by
    rintro ⟨i, eq⟩
    have eq' : i.val = j.val := congrArg Fin.val eq
    have := i.isLt
    omega
  simp only [queryLabel, queryRegisters_symm_workspace _ _ _ _ _ none, queryRegisters_apply]

private theorem queryLabel_eval {a b w : ℕ} (fits : a + b ≤ w)
    (H : (Fin a → Bool) → Fin b → Bool) (x : Fin w → Bool) :
    Circuit.eval (OracleCircuit.toCircuit w H [.query]) (ket x) = ket (queryLabel fits H x) := by
  let R := queryRegisters (a := a) (b := b) (Fin.castLEEmb fits)
  have code : OracleCircuit.toCircuit w H [.query] = [xorQuery H (Fin.castLEEmb fits)] := by
    simp [OracleCircuit.toCircuit, OracleGateCode.toPlacedGate?, fits]
  rw [code, Circuit.eval_cons, Circuit.eval_nil]
  conv_lhs => rw [← R.symm_apply_apply x]
  exact xorQuery_eval_ket H _ (R x).1 (R x).2.1 (R x).2.2

/-- Exact effect of the two native calls on every computational-basis label.
The live target receives the oracle answer only if the selector is set.
Even a nonzero physical accumulator is restored bit for bit. -/
theorem conditionalQuery_eval_ket {width addr response selector target : ℕ}
    (separate : addr + response ≤ target) (fits : target + response ≤ width)
    (controlAfter : target + response ≤ selector) (controlFits : selector < width)
    (H : (Fin addr → Bool) → Fin response → Bool) (x : Fin width → Bool) :
    Circuit.eval (OracleCircuit.toCircuit width H (conditionalQuery addr response selector target))
        (ket x) =
      ket (fun j => x j ^^ if inTarget : target ≤ j.val ∧ j.val < target + response then
        x ⟨selector, controlFits⟩ &&
          H (fun i : Fin addr => x ⟨i.val, by omega⟩) ⟨j.val - target, by omega⟩
        else false) := by
  let block := controlledCopies selector addr target response
  let C (z : Fin width → Bool) := GateCode.classicalRun block z
  have prefixFits : addr + response ≤ width := by omega
  let Q := queryLabel prefixFits H
  have classical := controlledCopies_classical controlFits separate fits (Or.inr (Or.inl controlAfter))
  have nativeCopy (z : Fin width → Bool) :
      Circuit.eval (OracleCircuit.toCircuit width H (classicalInstructions block)) (ket z) =
        ket (C z) := by
    rw [classicalInstructions_semantics, Circuit.eval_ofCodes_ket classical]
  have copyBits (z : Fin width → Bool) (j : Fin width) :
      C z j = (z j ^^ if inTarget : target ≤ j.val ∧ j.val < target + response then
        z ⟨selector, controlFits⟩ && z ⟨addr + (j.val - target), by omega⟩ else false) := by
    have blockSem := controlledCopies_run controlFits separate fits (Or.inr controlAfter) z
    change GateCode.classicalRun block z j = _
    rw [show GateCode.classicalRun block z = _ from blockSem, readBit_of_lt _ controlFits]
    by_cases inTarget : target ≤ j.val ∧ j.val < target + response
    · have wireFits : addr + (j.val - target) < width := by omega
      by_cases enabled : z ⟨selector, controlFits⟩ = true
      · rw [ite_eq_left enabled, dite_eq_left inTarget]
        simpa only [readBit_fin, ite_eq_left inTarget, readBit_of_lt _ wireFits, enabled, Bool.true_and]
          using copyCodes_run (Or.inl separate) fits z j.val
      · simp [enabled, inTarget]
    · by_cases enabled : z ⟨selector, controlFits⟩ = true
      · rw [ite_eq_left enabled, dite_eq_right inTarget]
        simpa only [readBit_fin, ite_eq_right inTarget] using
          copyCodes_run (Or.inl separate) fits z j.val
      · simp [enabled, inTarget]
  have copyOther (z : Fin width → Bool) (j : Fin width)
      (outside : ¬ (target ≤ j.val ∧ j.val < target + response)) : C z j = z j := by
    simp only [copyBits, dite_eq_right outside, Bool.xor_false]
  have atArg (z : Fin width → Bool) (i : Fin addr) :
      C z (addressWire prefixFits i) = z (addressWire prefixFits i) :=
    copyOther _ _ (by have := i.isLt; simp only [addressWire, Fin.castLEEmb_apply,
      Fin.val_castLE, Fin.val_castAdd]; omega)
  have atResp (z : Fin width → Bool) (i : Fin response) :
      C z (responseWire prefixFits i) = z (responseWire prefixFits i) :=
    copyOther _ _ (by have := i.isLt; simp only [responseWire, Fin.castLEEmb_apply,
      Fin.val_castLE, Fin.val_natAdd]; omega)
  have atCtrl (z : Fin width → Bool) : C z ⟨selector, controlFits⟩ = z ⟨selector, controlFits⟩ :=
    copyOther _ _ (by simp; omega)
  have querySel (z : Fin width → Bool) : Q z ⟨selector, controlFits⟩ = z ⟨selector, controlFits⟩ :=
    queryLabel_outside prefixFits H z _ (by simp; omega)
  have queryArg (z : Fin width → Bool) (i : Fin addr) :
      Q z (addressWire prefixFits i) = z (addressWire prefixFits i) :=
    queryLabel_address prefixFits H z i
  have queryResp (z : Fin width → Bool) (i : Fin response) :
      Q z (responseWire prefixFits i) =
        (z (responseWire prefixFits i) ^^ H (fun k => z (addressWire prefixFits k)) i) :=
    queryLabel_response prefixFits H z i
  rw [conditionalQuery, OracleCircuit.toCircuit_append, Circuit.eval_append,
    OracleCircuit.toCircuit_append, Circuit.eval_append, OracleCircuit.toCircuit_append,
    Circuit.eval_append]
  change Circuit.eval (OracleCircuit.toCircuit width H [.query])
    (Circuit.eval (OracleCircuit.toCircuit width H (classicalInstructions block))
      (Circuit.eval (OracleCircuit.toCircuit width H [.query])
        (Circuit.eval (OracleCircuit.toCircuit width H (classicalInstructions block)) (ket x)))) = _
  simp only [nativeCopy, queryLabel_eval prefixFits H]
  congr 1
  funext j
  change Q (C (Q (C x))) j = _
  by_cases address : j.val < addr
  · let i : Fin addr := ⟨j.val, address⟩
    have wire : addressWire prefixFits i = j := Fin.ext rfl
    have outside : ¬ (target ≤ j.val ∧ j.val < target + response) := by omega
    rw [dite_eq_right outside, Bool.xor_false, ← wire]
    simp only [queryArg, atArg]
  · by_cases answer : j.val < addr + response
    · let i : Fin response := ⟨j.val - addr, by omega⟩
      have wire : responseWire prefixFits i = j := Fin.ext (by simp [responseWire, i]; omega)
      have outside : ¬ (target ≤ j.val ∧ j.val < target + response) := by omega
      rw [dite_eq_right outside, Bool.xor_false, ← wire]
      simp only [queryResp, queryArg, atResp, atArg, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have qOutside (z : Fin width → Bool) : Q z j = z j :=
        queryLabel_outside prefixFits H z j (by omega)
      rw [qOutside]
      by_cases targetBit : target ≤ j.val ∧ j.val < target + response
      · let i : Fin response := ⟨j.val - target, by omega⟩
        have wire : responseWire prefixFits i = ⟨addr + (j.val - target), by omega⟩ :=
          Fin.ext rfl
        rw [dite_eq_left targetBit, copyBits, dite_eq_left targetBit, qOutside, querySel, atCtrl,
          copyBits, dite_eq_left targetBit, ← wire, queryResp]
        simp only [atArg, atResp]
        have arg : (fun k : Fin addr => x (addressWire prefixFits k)) =
            fun k => x ⟨k.val, by omega⟩ := rfl
        rw [arg]
        change (x j ^^ (x ⟨selector, controlFits⟩ && x (responseWire prefixFits i)) ^^
          (x ⟨selector, controlFits⟩ && (x (responseWire prefixFits i) ^^
            H (fun k : Fin addr => x ⟨k.val, by omega⟩) i))) =
          (x j ^^ (x ⟨selector, controlFits⟩ && H (fun k : Fin addr => x ⟨k.val, by omega⟩) i))
        cases x j <;> cases x ⟨selector, controlFits⟩ <;>
          cases x (responseWire prefixFits i) <;>
          cases H (fun k : Fin addr => x ⟨k.val, by omega⟩) i <;> rfl
      · rw [dite_eq_right targetBit, Bool.xor_false, copyOther _ _ targetBit, qOutside,
          copyOther _ _ targetBit]

end EchoOT.NativeImplementation
