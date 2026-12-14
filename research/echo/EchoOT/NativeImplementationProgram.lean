module

public import EchoOT.NativeImplementationSemantics
import all EchoOT.NativeImplementationOracle

/-!
# Evaluation on the guarded program's logical block

The lifted gate preserves an arbitrary entangled input on the logical block.
Its statement fixes the selector to a classical history and retains the
surrounding wires.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum

private theorem evalEmbed {sw width : ℕ} (e : Fin sw ↪ Fin width) (x : Fin width → Bool)
    (source : Circuit sw) (physical : Circuit width)
    (step : ∀ z : Fin sw → Bool,
      physical.eval (ket (glue e z x)) = embedState e x (source.eval (ket z)))
    (ψ : Qubits sw) :
    physical.eval (embedState e x ψ) = embedState e x (source.eval ψ) := by
  conv_lhs => rw [embedState_eq_sum, map_sum]
  conv_rhs => rw [← sum_smul_ket ψ, map_sum, map_sum]
  simp only [map_smul, step]

theorem shiftPhase_embed {sw width offset : ℕ} (h : offset + sw ≤ width)
    (g : PhaseGateCode) (valid : g.WellFormed sw)
    (x : Fin width → Bool) (ψ : Qubits sw) :
    Circuit.eval (Circuit.ofPhaseCodes width [shiftPhase offset g])
      (embedState (blockEmb offset h) x ψ) =
      embedState (blockEmb offset h) x ((Circuit.ofPhaseCodes sw [g]).eval ψ) := by
  let E := blockEmb offset h
  obtain ⟨p, flag, t, cs⟩ := g
  cases p with
  | false =>
    let src : GateCode := (flag,t,cs)
    change (Circuit.ofPhaseCodes width [(false,src.shift offset)]).eval (embedState E x ψ) =
      embedState E x ((Circuit.ofPhaseCodes sw [(false,src)]).eval ψ)
    simp only [show ([(false,src.shift offset)] : List PhaseGateCode) = [src.shift offset].map (false, ·) from rfl,
      show ([(false,src)] : List PhaseGateCode) = [src].map (false, ·) from rfl, Circuit.ofPhaseCodes_map]
    have all : ∀ g ∈ [src], GateCode.WellFormed sw g := fun g hg => by
      obtain rfl : g = src := List.mem_singleton.mp hg
      exact valid
    rw [show [src.shift offset] = [src].map (GateCode.shift offset) from rfl,
      Circuit.ofCodes_map_shift h all]
    exact Circuit.eval_mapWires_embedState _ E x ψ
  | true =>
    obtain ⟨len, nodup, bounds⟩ := valid
    have ht := bounds t (List.mem_cons_self ..)
    let t' : Fin sw := ⟨t,ht⟩
    apply evalEmbed
    intro z
    cases cs with
    | nil =>
      change (Circuit.ofPhaseCodes width [(true, flag, (E t').val, [])]).eval (ket (glue E z x)) =
        embedState E x ((Circuit.ofPhaseCodes sw [(true, flag, t'.val, [])]).eval (ket z))
      rw [phase_eval_noControl_ket, phase_eval_noControl_ket, glue_apply_emb, map_smul, embedState_ket]
    | cons c tail =>
      cases tail with
      | nil =>
        have hc := bounds c (by simp)
        let c' : Fin sw := ⟨c,hc⟩
        have distinct : c' ≠ t' := by
          intro same
          have ne : t ≠ c := by simpa using nodup
          exact ne (congrArg Fin.val same).symm
        change (Circuit.ofPhaseCodes width [(true,flag,(E t').val,[(E c').val])]).eval
            (ket (glue E z x)) =
          embedState E x ((Circuit.ofPhaseCodes sw [(true,flag,t'.val,[c'.val])]).eval (ket z))
        rw [phase_eval_ket flag (E t') (E c') (fun same => distinct (E.injective same)),
          phase_eval_ket flag t' c' distinct, glue_apply_emb, glue_apply_emb, map_smul, embedState_ket]
      | cons c' tail => simp at len

/-- An enabled elementary instruction is exactly its source operation on the
embedded logical state. The selector and scratch are preserved. -/
theorem guardedGate_active {L : ProgramLayout} {sw k width i : ℕ}
    (layout : L.Valid sw k width) (index : i < k) (g : PhaseGateCode) (good : g.WellFormed sw)
    (x : Fin width → Bool) (selected : x ⟨L.selector, layout.selector_lt⟩ = true)
    (clean : x ⟨L.scratch, by have hs := layout.dummyAfter; have hw := layout.fits; omega⟩ = false)
    (ψ : Qubits sw) :
    let E := blockEmb L.offset (layout.afterSource.trans layout.selector_lt.le)
    Circuit.eval (Circuit.ofPhaseCodes width
        (guardedGate L.selector L.scratch (L.dummyBase + i) (shiftPhase L.offset g)))
      (embedState E x ψ) =
      embedState E x ((Circuit.ofPhaseCodes sw [g]).eval ψ) := by
  dsimp only
  let E := blockEmb L.offset (layout.afterSource.trans layout.selector_lt.le)
  have scratch : L.scratch < L.dummyBase + i := by have := layout.dummyAfter; omega
  have dummy : L.dummyBase + i < width := by have := layout.fits; omega
  have moved := shiftPhase_wellFormed layout.afterSource g good
  have hsel (j : Fin sw) : E j ≠ ⟨L.selector, layout.selector_lt⟩ := by
    intro e
    have ev := congrArg Fin.val e
    have jlt := j.isLt
    have lim := layout.afterSource
    simp only [E, blockEmb_apply_val] at ev
    omega
  have hscratch (j : Fin sw) : E j ≠ ⟨L.scratch, by omega⟩ := by
    intro e
    have ev := congrArg Fin.val e
    have jlt := j.isLt
    have lim := layout.afterSource
    have before := layout.scratchAfter
    simp only [E, blockEmb_apply_val] at ev
    omega
  apply evalEmbed
  intro z
  rw [guardedGate_eval_ket layout.scratchAfter scratch dummy _ moved _
       ((glue_of_not _ _ _ hscratch).trans clean)]
  simp only [glue_of_not _ _ _ hsel, selected, ite_true]
  rw [← embedState_ket]
  exact shiftPhase_embed _ g good x (ket z)

/-- An enabled query is exactly the source query on the embedded logical state. -/
theorem guardedOracle_active {L : ProgramLayout} {sw k width : ℕ}
    (layout : L.Valid sw k width)
    (H : (Fin L.address → Bool) → Fin L.response → Bool) (x : Fin width → Bool)
    (selected : x ⟨L.selector, layout.selector_lt⟩ = true)
    (clean : ∀ j : Fin width, j.val < L.address → x j = false) (ψ : Qubits sw) :
    let E := blockEmb L.offset (layout.afterSource.trans layout.selector_lt.le)
    Circuit.eval (OracleCircuit.toCircuit width H (guardedOracle L)) (embedState E x ψ) =
      embedState E x ((OracleCircuit.toCircuit sw H [.query]).eval ψ) := by
  dsimp only
  let E := blockEmb L.offset (layout.afterSource.trans layout.selector_lt.le)
  have Eb (i : Fin sw) : (E i).val = L.offset + i.val :=
    (blockEmb_apply_val _ _ _).trans (Nat.add_comm _ _)
  have sourceEnd := layout.afterSource
  have scratchEnd := layout.beforeSource
  have q := layout.oracleFits
  have hsel (i : Fin sw) : E i ≠ ⟨L.selector, layout.selector_lt⟩ := by
    intro same
    have vals := congrArg Fin.val same
    have hi := i.isLt
    rw [Eb] at vals
    change L.offset + i.val = L.selector at vals
    exact (by omega : False)
  apply evalEmbed
  intro z
  have cleanRaw (j : Fin width) (hj : j.val < L.address) : glue E z x j = false := by
    rw [glue_of_not _ _ _ (fun i same => by
      have vals := congrArg Fin.val same
      rw [Eb] at vals
      omega)]
    exact clean j hj
  rw [guardedOracle_eval_ket layout H (glue E z x) cleanRaw, queryLabel_eval q H z, embedState_ket]
  simp only [glue_of_not _ _ _ hsel, selected, Bool.true_and]
  have loaded (i : Fin L.address) :
      glue E z x ⟨L.offset + i.val, layout.logicalAddress_lt i⟩ = z (addressWire q i) := by
    have h : ⟨L.offset + i.val, layout.logicalAddress_lt i⟩ = E (addressWire q i) := by
      apply Fin.ext
      rw [Eb]
      rfl
    rw [h, glue_apply_emb]
  congr 1
  funext j
  by_cases physical : ∃ i, E i = j
  · obtain ⟨i, rfl⟩ := physical
    rw [glue_apply_emb, glue_apply_emb]
    simp only [Eb, loaded]
    by_cases addr : i.val < L.address
    · have tag : i = addressWire q ⟨i.val, addr⟩ := Fin.ext rfl
      rw [dite_eq_right (by omega), Bool.xor_false]
      conv_rhs => rw [tag, queryLabel_address]
      rw [← tag]
    · by_cases response : i.val < L.address + L.response
      · let b : Fin L.response := ⟨i.val - L.address, by omega⟩
        have tag : i = responseWire q b := Fin.ext (by simp [responseWire, b]; omega)
        have inside : L.offset + L.address ≤ L.offset + i.val ∧
            L.offset + i.val < L.offset + L.address + L.response := by omega
        rw [dite_eq_left inside]
        conv_rhs => rw [tag, queryLabel_response]
        have ix : (⟨L.offset + i.val - (L.offset + L.address), by omega⟩ : Fin L.response) = b :=
          Fin.ext (by dsimp [b]; omega)
        rw [ix, ← tag]
      · rw [dite_eq_right (by omega), Bool.xor_false, queryLabel_outside q H z i (by omega)]
  · have outside (i : Fin sw) : E i ≠ j := fun eq => physical ⟨i, eq⟩
    have notResponse : ¬ (L.offset + L.address ≤ j.val ∧
        j.val < L.offset + L.address + L.response) := by
      intro hr
      let i : Fin sw := ⟨j.val - L.offset, by omega⟩
      apply outside i
      exact Fin.ext (by rw [Eb]; dsimp [i]; omega)
    rw [dite_eq_right notResponse, Bool.xor_false, glue_of_not _ _ _ outside,
      glue_of_not _ _ _ outside]

/-- The complete selected instruction list computes precisely the original
native circuit on the logical state, for every state and fixed shared oracle. -/
theorem guardProgram_active {L : ProgramLayout} {sw width : ℕ} (code : OracleCircuit)
    (layout : L.Valid sw code.length width)
    (good : ∀ g ∈ code, g.WellFormed L.address L.response sw)
    (H : (Fin L.address → Bool) → Fin L.response → Bool) (x : Fin width → Bool)
    (selected : x ⟨L.selector, layout.selector_lt⟩ = true)
    (scratch : x ⟨L.scratch, by have hs := layout.dummyAfter; have hw := layout.fits; omega⟩ = false)
    (address : ∀ j : Fin width, j.val < L.address → x j = false) (ψ : Qubits sw) :
    let E := blockEmb L.offset (layout.afterSource.trans layout.selector_lt.le)
    Circuit.eval (OracleCircuit.toCircuit width H (guardProgram L code)) (embedState E x ψ) =
      embedState E x ((OracleCircuit.toCircuit sw H code).eval ψ) := by
  induction code generalizing L ψ with
  | nil => simp [guardProgram, OracleCircuit.toCircuit, Circuit.eval_nil]
  | cons g gs ih =>
    let next := { L with dummyBase := L.dummyBase + 1 }
    have more : next.Valid sw gs.length width := {
      oracleFits := layout.oracleFits
      beforeSource := layout.beforeSource
      afterSource := layout.afterSource
      scratchAfter := layout.scratchAfter
      dummyAfter := by have := layout.dummyAfter; dsimp [next]; omega
      fits := by
        have h := layout.fits
        simp only [List.length_cons, next] at *
        omega }
    have tailGood (i : OracleGateCode) (hi : i ∈ gs) : i.WellFormed next.address next.response sw :=
      good i (List.mem_cons_of_mem _ hi)
    have tailStep (u : Qubits sw) := ih more tailGood H selected scratch address u
    have headGood : g.WellFormed L.address L.response sw := good _ (List.mem_cons_self ..)
    have splitExecution :
        Circuit.eval (OracleCircuit.toCircuit sw H (g :: gs)) ψ =
          Circuit.eval (OracleCircuit.toCircuit sw H gs)
            (Circuit.eval (OracleCircuit.toCircuit sw H [g]) ψ) := by
      change Circuit.eval (OracleCircuit.toCircuit sw H ([g] ++ gs)) ψ = _
      rw [OracleCircuit.toCircuit_append, Circuit.eval_append]
    dsimp only
    rw [guardProgram_cons, OracleCircuit.toCircuit_append, Circuit.eval_append]
    rw [splitExecution]
    cases g with
    | query =>
      rw [guardedInstruction, guardedOracle_active layout H x selected address]
      exact tailStep _
    | gate g =>
      rw [guardedInstruction, OracleCircuit.toCircuit_map_gate,
        guardedGate_active layout (show 0 < (OracleGateCode.gate g :: gs).length by simp)
          g headGood x selected scratch]
      have tag :
          OracleCircuit.toCircuit sw H [OracleGateCode.gate g] = Circuit.ofPhaseCodes sw [g] :=
        OracleCircuit.toCircuit_map_gate H [g]
      rw [tag]
      exact tailStep _

end EchoOT.NativeImplementation
