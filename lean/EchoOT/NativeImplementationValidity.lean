module

public import EchoOT.NativeImplementationCompiler

/-!
# Layout validity for guarded native programs

The source code uses the logical register only. The translated instructions
fit in the physical register and use only legal native gates.
-/

public section

namespace EchoOT.NativeImplementation

open Cslib.Quantum

structure ProgramLayout.Valid (L : ProgramLayout) (sourceWidth sourceLength width : ℕ) : Prop where
  oracleFits : L.address + L.response ≤ sourceWidth
  beforeSource : L.address + L.response ≤ L.offset
  afterSource : L.offset + sourceWidth ≤ L.selector
  scratchAfter : L.selector < L.scratch
  dummyAfter : L.scratch < L.dummyBase
  fits : L.dummyBase + sourceLength ≤ width

theorem shiftPhase_wellFormed {w width offset : ℕ} (fits : offset + w ≤ width)
    (g : PhaseGateCode) (valid : g.WellFormed w) : (shiftPhase offset g).WellFormed width := by
  obtain ⟨p, flag, target, controls⟩ := g
  cases p with
  | false => exact GateCode.WellFormed.shift fits valid
  | true =>
    obtain ⟨count, distinct, bounded⟩ := valid
    refine ⟨by simpa [shiftPhase, GateCode.shift] using count, ?_, ?_⟩
    · simpa [shiftPhase, GateCode.shift, List.map_cons] using
        distinct.map (f := (· + offset)) (fun _ _ eq => Nat.add_right_cancel eq)
    · intro i mem
      simp only [List.mem_cons, List.mem_map] at mem
      rcases mem with rfl | ⟨j, hj, rfl⟩
      · have h := bounded target (List.mem_cons_self ..)
        omega
      · have h := bounded j (List.mem_cons_of_mem _ hj)
        omega

private theorem phase_ofClassical {w : ℕ} {gs : List GateCode} (h : GateCode.IsClassical w gs) :
    ∀ g ∈ gs.map (false, ·), PhaseGateCode.WellFormed w g := by
  intro g mem
  obtain ⟨pg, hp, rfl⟩ := List.mem_map.mp mem
  exact (h pg hp).2

private theorem hadamard_routing_wellFormed {w : ℕ} (c a b : Fin w)
    (ca : c ≠ a) (cb : c ≠ b) (ab : a ≠ b) :
    ∀ g ∈ (dispatchHadamard c.val a.val b.val).map (false, ·), PhaseGateCode.WellFormed w g := by
  intro g mem
  obtain ⟨pg, hp, rfl⟩ := List.mem_map.mp mem
  simp only [dispatchHadamard, List.mem_append, List.mem_singleton] at hp
  rcases hp with (h | rfl) | h
  · exact (controlledSwap_classical c a b ca cb ab pg h).2
  · exact ⟨a.isLt, rfl⟩
  · exact (controlledSwap_classical c a b ca cb ab pg h).2

theorem guardedGate_wellFormed {sel scratch dummy width : ℕ}
    (selBefore : sel < scratch) (scratchBefore : scratch < dummy) (dummyFits : dummy < width)
    (g : PhaseGateCode) (valid : g.WellFormed sel) :
    ∀ h ∈ guardedGate sel scratch dummy g, PhaseGateCode.WellFormed width h := by
  obtain ⟨p, flag, target, controls⟩ := g
  let c : Fin width := ⟨sel, by omega⟩
  let s : Fin width := ⟨scratch, by omega⟩
  let d : Fin width := ⟨dummy, dummyFits⟩
  have cd : c ≠ d := by simp [c, d, Fin.ext_iff]; omega
  have sc : s ≠ c := by simp [s, c, Fin.ext_iff]; omega
  have controlFits : sel < width := by omega
  cases p with
  | true =>
    obtain ⟨len, nodup, bounds⟩ := valid
    have ht := bounds target (List.mem_cons_self ..)
    cases controls with
    | nil =>
      intro h hm
      have eq : h = (true, flag, target, [sel]) := by simpa [guardedGate] using hm
      subst h
      have targetFits : target < width := by omega
      simp [PhaseGateCode.WellFormed, show target ≠ sel by omega, targetFits, controlFits]
    | cons x tail =>
      cases tail with
      | nil =>
        have hx := bounds x (by simp)
        let t : Fin width := ⟨target, by omega⟩
        let q : Fin width := ⟨x, by omega⟩
        have sd : s ≠ q := by simp [s, q, Fin.ext_iff]; omega
        have cq : c ≠ q := by simp [c, q, Fin.ext_iff]; omega
        have st : s ≠ t := by simp [s, t, Fin.ext_iff]; omega
        simpa [guardedGate, c, s, t, q] using conditionalPhase_wellFormed flag c s t q sc sd cq st
      | cons y tail => simp at len
  | false =>
    cases flag with
    | true =>
      obtain ⟨ht, eq⟩ := valid
      subst controls
      let t : Fin width := ⟨target, by omega⟩
      have ct : c ≠ t := by simp [c, t, Fin.ext_iff]; omega
      have dt : d ≠ t := by simp [d, t, Fin.ext_iff]; omega
      simpa [guardedGate, c, d, t] using hadamard_routing_wellFormed c d t cd ct dt
    | false =>
      obtain ⟨len, nodup, bounds⟩ := valid
      have ht := bounds target (List.mem_cons_self ..)
      let t : Fin width := ⟨target, by omega⟩
      cases controls with
      | nil =>
        intro h hm
        have eq : h = (false, false, target, [sel]) := by simpa [guardedGate] using hm
        subst h
        have targetFits : target < width := by omega
        change GateCode.WellFormed width (false, target, [sel])
        simp [GateCode.WellFormed, show target ≠ sel by omega, targetFits, controlFits]
      | cons x tail =>
        have hx := bounds x (by simp)
        let q : Fin width := ⟨x, by omega⟩
        have ct : t ≠ c := by simp [c, t, Fin.ext_iff]; omega
        have cq : c ≠ q := by simp [c, q, Fin.ext_iff]; omega
        cases tail with
        | nil =>
          have tq : t ≠ q := by
            have h : target ≠ x := by simpa using nodup
            exact fun eq => h (congrArg Fin.val eq)
          intro h hm
          have eq : h = (false, toffoliCode target sel x) := by simpa [guardedGate] using hm
          subst h
          exact toffoliCode_wellFormed t c q ct tq cq
        | cons y tail =>
          cases tail with
          | nil =>
            have hy := bounds y (by simp)
            let r : Fin width := ⟨y, by omega⟩
            have sq : s ≠ q := by simp [s, q, Fin.ext_iff]; omega
            have sr : s ≠ r := by simp [s, r, Fin.ext_iff]; omega
            have ts : t ≠ s := by simp [t, s, Fin.ext_iff]; omega
            have tr : t ≠ r := by
              have h : target ≠ y := fun same => (List.nodup_cons.mp nodup).1 (by simp [same])
              exact fun eq => h (congrArg Fin.val eq)
            simpa [guardedGate, c, s, t, q, r] using
              phase_ofClassical (conditionalToffoli_wellFormed c s t q r sc sq cq ts tr sr)
          | cons z tail => simp at len

theorem guardedOracle_wellFormed {L : ProgramLayout} {sw k width : ℕ}
    (layout : L.Valid sw k width) :
    ∀ g ∈ guardedOracle L, g.WellFormed L.address L.response width := by
  obtain ⟨oracleFits, beforeSource, afterSource, scratchAfter, dummyAfter, fits⟩ := layout
  have src : L.offset + L.address ≤ width := by omega
  have dst : 0 + L.address ≤ width := by omega
  have noalias : 0 + L.address ≤ L.offset := by omega
  have c : L.selector < width := by omega
  have wf := classicalInstructions_wellFormed (a := L.address) (b := L.response)
    (copyCodes_classical (Or.inr noalias) src dst)
  intro g mem
  simp only [guardedOracle, List.mem_append] at mem
  rcases mem with (h | h) | h
  · exact wf g h
  · apply conditionalQuery_wellFormed _ _ _ c g h <;> omega
  · exact wf g h

theorem guardProgram_wellFormed {L : ProgramLayout} {sw width : ℕ} (code : OracleCircuit)
    (layout : L.Valid sw code.length width)
    (correct : ∀ g ∈ code, g.WellFormed L.address L.response sw) :
    ∀ g ∈ guardProgram L code, g.WellFormed L.address L.response width := by
  intro g mem
  obtain ⟨⟨original, i⟩, indexed, mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨hi, atIndex⟩ := List.mem_zipIdx' indexed
  have good : original.WellFormed L.address L.response sw :=
    correct original (atIndex ▸ List.getElem_mem hi)
  cases original with
  | query => exact guardedOracle_wellFormed layout g mem
  | gate h =>
    obtain ⟨gate, gm, rfl⟩ := List.mem_map.mp mem
    have shifted : (shiftPhase L.offset h).WellFormed L.selector :=
      shiftPhase_wellFormed layout.afterSource h good
    have dummy : L.dummyBase + i < width := by have := layout.fits; omega
    exact guardedGate_wellFormed layout.scratchAfter
      (layout.dummyAfter.trans_le (Nat.le_add_right _ _)) dummy _ shifted gate gm

end EchoOT.NativeImplementation
