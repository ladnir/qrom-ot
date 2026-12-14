module

public import EchoOT.NativeImplementationValidity

/-!
# Semantics of guarded native instructions

The physical query scratch is returned intact. A disabled query has the
identity action on every logical basis vector, and an enabled query performs
the source query on the translated block.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum

theorem ProgramLayout.Valid.selector_lt {L : ProgramLayout} {sw k width : ℕ} (h : L.Valid sw k width) :
    L.selector < width := by
  obtain ⟨_, _, _, hs, hd, hw⟩ := h
  omega

theorem ProgramLayout.Valid.logicalAddress_lt {L : ProgramLayout} {sw k width : ℕ}
    (h : L.Valid sw k width) (i : Fin L.address) : L.offset + i.val < width := by
  obtain ⟨hq, _, hl, hs, hd, hw⟩ := h
  have := i.isLt
  omega

private theorem classicalSingleton_eval {width : ℕ} (g : GateCode) (classical : g.1 = false)
    (wf : g.WellFormed width) (x : Fin width → Bool) :
    Circuit.eval (Circuit.ofPhaseCodes width [(false,g)]) (ket x) =
      ket (g.classicalStep x) := by
  rw [show ([(false,g)] : List PhaseGateCode) = [g].map (false, ·) from rfl,
    Circuit.ofPhaseCodes_map, Circuit.eval_ofCodes_ket]
  · simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil]
  · intro a ha
    obtain rfl : a = g := List.mem_singleton.mp ha
    exact ⟨classical, wf⟩

private theorem classicalGuard_eval {width : ℕ} (c : Fin width) (g : GateCode)
    (classical : g.1 = false) (wf : g.WellFormed width)
    (addValid : (g.addControl c.val).WellFormed width) (x : Fin width → Bool) :
    Circuit.eval (Circuit.ofPhaseCodes width [(false, g.addControl c.val)]) (ket x) =
      if x c then Circuit.eval (Circuit.ofPhaseCodes width [(false,g)]) (ket x) else ket x := by
  rw [classicalSingleton_eval (g.addControl c.val) classical addValid,
    classicalSingleton_eval g classical wf,
    GateCode.classicalStep_addControl g c]
  by_cases h : x c <;> simp [h]

/-- Every native elementary instruction agrees with its guarded translation on a
basis history. A disabled Hadamard operates only on its assigned dummy. -/
theorem guardedGate_eval_ket {sel scratch dummy width : ℕ}
    (selBefore : sel < scratch) (scratchBefore : scratch < dummy) (dummyFits : dummy < width)
    (g : PhaseGateCode) (valid : g.WellFormed sel) (x : Fin width → Bool)
    (scratchClean : x ⟨scratch, by omega⟩ = false) :
    Circuit.eval (Circuit.ofPhaseCodes width (guardedGate sel scratch dummy g)) (ket x) =
      if x ⟨sel, by omega⟩ then Circuit.eval (Circuit.ofPhaseCodes width [g]) (ket x)
      else if !g.1 && g.2.1 then Circuit.eval (Circuit.ofCodes width [(true,dummy,[])]) (ket x)
      else ket x := by
  have native := guardedGate_wellFormed selBefore scratchBefore dummyFits g valid
  have source := shiftPhase_wellFormed (offset := 0) (show 0 + sel ≤ width by omega) g valid
  obtain ⟨p, flag, target, controls⟩ := g
  have onOriginal : PhaseGateCode.WellFormed width (p, flag, target, controls) := by
    simpa [shiftPhase, GateCode.shift] using source
  let c : Fin width := ⟨sel, by omega⟩
  let s : Fin width := ⟨scratch, by omega⟩
  let d : Fin width := ⟨dummy, dummyFits⟩
  have far : c ≠ d := fun h => by have := congrArg Fin.val h; simp [c,d] at this; omega
  have sc : s ≠ c := fun h => by have := congrArg Fin.val h; simp [s,c] at this; omega
  cases p with
  | true =>
    obtain ⟨len, nodup, bounds⟩ := valid
    have ht := bounds target (List.mem_cons_self ..)
    let t : Fin width := ⟨target, by omega⟩
    have ct : c ≠ t := fun h => by have := congrArg Fin.val h; simp [c,t] at this; omega
    cases controls with
    | nil =>
      have work := phase_eval_ket flag t c ct x
      have plain := phase_eval_noControl_ket flag t x
      simp only [guardedGate, List.isEmpty_nil, ite_true, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ite_false]
      change (Circuit.ofPhaseCodes width [(true,flag,t.val,[c.val])]).eval (ket x) =
        if x c then (Circuit.ofPhaseCodes width [(true,flag,t.val,[])]).eval (ket x) else ket x
      rw [work, plain]
      by_cases selected : x c <;> simp [selected]
    | cons y tail =>
      cases tail with
      | nil =>
        have hy := bounds y (by simp)
        let q : Fin width := ⟨y, by omega⟩
        have sq : s ≠ q := fun h => by have := congrArg Fin.val h; simp [s,q] at this; omega
        have cq : c ≠ q := fun h => by have := congrArg Fin.val h; simp [c,q] at this; omega
        have st : s ≠ t := fun h => by have := congrArg Fin.val h; simp [s,t] at this; omega
        have qt : q ≠ t := fun eq => by
          have h := congrArg Fin.val eq
          have distinct : target ≠ y := by simpa using nodup
          exact distinct h.symm
        simpa [guardedGate, c, s, t, q] using
          conditionalPhase_eval_ket flag c s t q sc sq cq st qt x scratchClean
      | cons y tail => simp at len
  | false =>
    cases flag with
    | true =>
      obtain ⟨ht, empty⟩ := valid
      subst controls
      let t : Fin width := ⟨target, by omega⟩
      have ct : c ≠ t := fun h => by have := congrArg Fin.val h; simp [c,t] at this; omega
      have dt : d ≠ t := fun h => by have := congrArg Fin.val h; simp [d,t] at this; omega
      simp only [guardedGate, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.and_self,
        Circuit.ofPhaseCodes_map]
      rw [show ([(false, true, target, [])] : List PhaseGateCode) = [(true, target, [])].map
        (false, ·) from rfl, Circuit.ofPhaseCodes_map]
      change (Circuit.ofCodes width (dispatchHadamard c.val d.val t.val)).eval (ket x) =
        if x c then (Circuit.ofCodes width [(true, t.val, [])]).eval (ket x)
        else (Circuit.ofCodes width [(true,d.val,[])]).eval (ket x)
      rw [dispatchHadamard_eval_ket c d t far ct dt]
      by_cases selected : x c <;> simp [selected]
    | false =>
      obtain ⟨len, nodup, bounds⟩ := valid
      have ht := bounds target (List.mem_cons_self ..)
      cases controls with
      | nil =>
        let gate : GateCode := (false, target, [])
        have next : (gate.addControl c.val).WellFormed width :=
          native (false, gate.addControl c.val) (by simp [guardedGate, gate, c, GateCode.addControl])
        exact classicalGuard_eval c gate rfl onOriginal next x
      | cons a tail =>
        have ha := bounds a (by simp)
        cases tail with
        | nil =>
          let gate : GateCode := (false, target, [a])
          have next : (gate.addControl c.val).WellFormed width := native (false, gate.addControl c.val) (by
            simp [guardedGate, gate, c, GateCode.addControl, toffoliCode])
          exact classicalGuard_eval c gate rfl onOriginal next x
        | cons b tail =>
          cases tail with
          | nil =>
            have hb := bounds b (by simp)
            let t : Fin width := ⟨target, by omega⟩
            let a' : Fin width := ⟨a, by omega⟩
            let b' : Fin width := ⟨b, by omega⟩
            have sa : s ≠ a' := fun h => by have := congrArg Fin.val h; simp [s,a'] at this; omega
            have sb : s ≠ b' := fun h => by have := congrArg Fin.val h; simp [s,b'] at this; omega
            have ca : c ≠ a' := fun h => by have := congrArg Fin.val h; simp [c,a'] at this; omega
            have tc : t ≠ c := fun h => by have := congrArg Fin.val h; simp [c,t] at this; omega
            have ts : t ≠ s := fun h => by have := congrArg Fin.val h; simp [s,t] at this; omega
            have ta : t ≠ a' := fun h => (List.nodup_cons.mp nodup).1
              (List.mem_cons.mpr (Or.inl (show target = a from congrArg Fin.val h)))
            have tb : t ≠ b' := fun h => (List.nodup_cons.mp nodup).1
              (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (show target = b from congrArg Fin.val h))))
            simp only [guardedGate, Bool.false_eq_true, ite_false, List.isEmpty_cons, List.length_cons,
              List.length_nil, Nat.reduceAdd, Nat.reduceBEq, List.getD_cons_zero, List.getD_cons_succ,
              Circuit.ofPhaseCodes_map, Bool.not_false, Bool.and_false]
            change _ = if x c then (Circuit.ofPhaseCodes width [(false, toffoliCode t.val a'.val b'.val)]).eval
              (ket x) else ket x
            rw [conditionalToffoli_eval_ket c s t a' b' sc sa ca tc ta ts tb sb x scratchClean,
              classicalSingleton_eval (toffoliCode t.val a'.val b'.val) rfl onOriginal]
            by_cases selected : x c <;> simp [selected]
          | cons z tail => simp at len

theorem guardedOracle_eval_ket {L : ProgramLayout} {sw k width : ℕ}
    (layout : L.Valid sw k width)
    (H : (Fin L.address → Bool) → Fin L.response → Bool)
    (x : Fin width → Bool)
    (clean : ∀ j : Fin width, j.val < L.address → x j = false) :
    let target := L.offset + L.address
    Circuit.eval (OracleCircuit.toCircuit width H (guardedOracle L)) (ket x) =
      ket (fun j => x j ^^
        if live : target ≤ j.val ∧ j.val < target + L.response then
          x ⟨L.selector, layout.selector_lt⟩ &&
            H (fun i : Fin L.address => x ⟨L.offset + i.val, layout.logicalAddress_lt i⟩)
              ⟨j.val - target, by omega⟩
        else false) := by
  obtain ⟨oFits, prefixBound, offFits, selectorBefore, scratchBefore, allFits⟩ := layout
  let target := L.offset + L.address
  have controlFits : L.selector < width := by omega
  have targetFits : target + L.response ≤ width := by dsimp only [target]; omega
  have targetBefore : target + L.response ≤ L.selector := by dsimp only [target]; omega
  have prefixFits : L.address + L.response ≤ target := by dsimp only [target]; omega
  have moveDisjoint : L.offset + L.address ≤ 0 ∨ 0 + L.address ≤ L.offset := Or.inr (by omega)
  have moveSource : L.offset + L.address ≤ width := by omega
  have moveTarget : 0 + L.address ≤ width := by omega
  let code := copyCodes L.offset 0 L.address
  let move := GateCode.classicalRun (m := width) code
  have hw := copyCodes_classical moveDisjoint moveSource moveTarget
  have copy (z : Fin width → Bool) :
      Circuit.eval (OracleCircuit.toCircuit width H (classicalInstructions code)) (ket z) =
        ket (move z) := by
    rw [classicalInstructions_semantics, Circuit.eval_ofCodes_ket hw]
  have changeAt (z : Fin width → Bool) (j : Fin width) (inPrefix : j.val < L.address) :
      move z j = (z j ^^ z ⟨L.offset + j.val, by omega⟩) := by
    have inside : 0 ≤ j.val ∧ j.val < 0 + L.address := by omega
    have atSource : L.offset + j.val < width := by omega
    simpa only [readBit_fin, ite_eq_left inside, readBit_of_lt _ atSource, Nat.sub_zero]
      using copyCodes_run moveDisjoint moveTarget z j.val
  have keep (z : Fin width → Bool) (j : Fin width) (outside : L.address ≤ j.val) :
      move z j = z j := by
    have skip : ¬ (0 ≤ j.val ∧ j.val < 0 + L.address) := by omega
    simpa only [readBit_fin, ite_eq_right skip, Bool.xor_false]
      using copyCodes_run moveDisjoint moveTarget z j.val
  rw [guardedOracle, OracleCircuit.toCircuit_append, Circuit.eval_append,
    OracleCircuit.toCircuit_append, Circuit.eval_append]
  change Circuit.eval (OracleCircuit.toCircuit width H (classicalInstructions code))
    (Circuit.eval (OracleCircuit.toCircuit width H (conditionalQuery L.address L.response L.selector target))
      (Circuit.eval (OracleCircuit.toCircuit width H (classicalInstructions code)) (ket x))) = _
  rw [copy, conditionalQuery_eval_ket prefixFits targetFits targetBefore controlFits, copy]
  congr 1
  funext j
  let Q : Fin width → Bool := fun j => move x j ^^
    if live : target ≤ j.val ∧ j.val < target + L.response then
      move x ⟨L.selector, controlFits⟩ &&
        H (fun i : Fin L.address => move x ⟨i.val, by omega⟩) ⟨j.val - target, by omega⟩
    else false
  change move Q j = _
  have loaded (i : Fin L.address) : move x ⟨i.val, by omega⟩ =
      x ⟨L.offset + i.val, by omega⟩ := by
    rw [changeAt _ _ i.isLt, clean _ i.isLt, Bool.false_xor]
  by_cases inPrefix : j.val < L.address
  · have ns : ¬ (target ≤ j.val ∧ j.val < target + L.response) := by dsimp [target]; omega
    have ns' : ¬ (target ≤ L.offset + j.val ∧ L.offset + j.val < target + L.response) := by
      dsimp [target]; omega
    rw [changeAt Q j inPrefix, dite_eq_right ns, Bool.xor_false]
    simp only [Q, dite_eq_right ns, dite_eq_right ns', Bool.xor_false]
    rw [changeAt x j inPrefix,
      keep x ⟨L.offset + j.val, by omega⟩ (show L.address ≤ L.offset + j.val by omega),
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rw [keep Q j (by omega)]
    simp only [Q, keep x j (by omega),
      keep x ⟨L.selector, controlFits⟩ (show L.address ≤ L.selector by omega), loaded]
    rfl

end EchoOT.NativeImplementation
