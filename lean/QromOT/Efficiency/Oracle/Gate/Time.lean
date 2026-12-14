import QromOT.Efficiency.Oracle.Gate.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! # Uniform canonicalization for CSLib’s elementary gate decoder -/

namespace QromOT.BatchOT.Global.CertifiedGate

open Cslib Cslib.Crypto.Protocols.UC.Quantum Cslib.Quantum Turing.MultiTapeTM ComputableInPolyTime

private abbrev controls (c : PhaseGateCode) : List ℕ := c.gate.controls
private abbrev target (c : PhaseGateCode) : ℕ := c.gate.target
private abbrev control (c : PhaseGateCode) (j : ℕ) : ℕ := (controls c).getD j 0

private noncomputable def phase (k : ℕ) (inv : Bool) : Gate k :=
  bif inv then (Gate.ctrlPhase k)⁻¹ else Gate.ctrlPhase k

private noncomputable def code₁ (U : Gate 1) (c : PhaseGateCode) : Option PhaseGateCode :=
  some (gateCodeAt U ![target c])

private noncomputable def code₂ (U : Gate 2) (c : PhaseGateCode) : Option PhaseGateCode :=
  some (gateCodeAt U ![control c 0, target c])

private noncomputable def code₃ (U : Gate 3) (c : PhaseGateCode) : Option PhaseGateCode :=
  some (gateCodeAt U ![control c 0, control c 1, target c])

private abbrev singleControl (c : PhaseGateCode) : Prop :=
  (controls c).length = 1 ∧ control c 0 ≠ target c

private abbrev doubleControl (c : PhaseGateCode) : Prop :=
  (controls c).length = 2 ∧ control c 0 ≠ control c 1 ∧
    control c 0 ≠ target c ∧ control c 1 ≠ target c

private noncomputable def canonicalGateCodeImpl (c : PhaseGateCode) : Option PhaseGateCode :=
  if c.isPhase then
    if (controls c).length = 0 then
      if c.gate.isHadamard then code₁ (phase 1 true) c else code₁ (phase 1 false) c
    else if singleControl c then
      if c.gate.isHadamard then code₂ (phase 2 true) c else code₂ (phase 2 false) c
    else none
  else if c.gate.isHadamard then
    if (controls c).length = 0 then code₁ Gate.hadamard c else none
  else if (controls c).length = 0 then code₁ Gate.not c
  else if singleControl c then code₂ Gate.cnot c
  else if doubleControl c then code₃ Gate.toffoli c
  else none

private theorem canonicalGateCodeImpl_eq (c : PhaseGateCode) :
    canonicalGateCodeImpl c = canonicalGateCode? c := by
  obtain ⟨p, h, t, cs⟩ := c
  have hb : ∀ j ∈ t :: cs, j < gateCodeWidth ⟨p, h, t, cs⟩ :=
    fun _ hj => lt_gateCodeWidth hj
  have ht := hb t List.mem_cons_self
  rcases cs with _ | ⟨a, _ | ⟨b, _ | ⟨d, ds⟩⟩⟩
  · cases p <;> cases h <;>
      simp [canonicalGateCodeImpl, canonicalGateCode?, PhaseGateCode.toPlacedGate?,
        GateCode.toPlacedGate?, ht, code₁, phase, PlacedGate.ctrlPhase] <;>
      (congr 2; funext i; fin_cases i; rfl)
  · have ha := hb a (List.mem_cons_of_mem _ List.mem_cons_self)
    by_cases he : a = t
    · cases p <;> cases h <;>
        simp [canonicalGateCodeImpl, canonicalGateCode?, PhaseGateCode.toPlacedGate?,
          GateCode.toPlacedGate?, singleControl, doubleControl, controls, control, target, he]
    · cases p <;> cases h <;>
        simp [canonicalGateCodeImpl, canonicalGateCode?, PhaseGateCode.toPlacedGate?,
          GateCode.toPlacedGate?, singleControl, controls, control, target,
          ha, ht, he, code₂, phase,
          PlacedGate.ctrlPhase] <;>
        (congr 2; funext i; fin_cases i <;> rfl)
  · have ha := hb a (List.mem_cons_of_mem _ List.mem_cons_self)
    have hb' := hb b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    by_cases he : a ≠ b ∧ a ≠ t ∧ b ≠ t
    · cases p <;> cases h <;>
        simp [canonicalGateCodeImpl, canonicalGateCode?, PhaseGateCode.toPlacedGate?,
          GateCode.toPlacedGate?, singleControl, doubleControl, controls, control, target,
          ha, hb', ht, he, code₃]
      congr 2
      funext i
      fin_cases i <;> rfl
    · cases p <;> cases h <;>
        simp [canonicalGateCodeImpl, canonicalGateCode?, PhaseGateCode.toPlacedGate?,
          GateCode.toPlacedGate?, singleControl, doubleControl, controls, control, target,
          ha, hb', ht, he]
  · cases p <;> cases h <;>
      simp [canonicalGateCodeImpl, canonicalGateCode?, PhaseGateCode.toPlacedGate?,
        GateCode.toPlacedGate?, singleControl, doubleControl, controls]

private theorem polyTime_target : ComputableInPolyTime target encPhaseGateCode encUnary :=
  by unfold target; fun_prop

private theorem polyTime_controls : ComputableInPolyTime controls encPhaseGateCode (encList encUnary) :=
  by unfold controls; fun_prop

private theorem polyTime_control (j : ℕ) :
    ComputableInPolyTime (fun c => control c j) encPhaseGateCode encUnary :=
  listGetDWithInput polyTime_controls (const j) 0

private theorem polyTime_code₁ (U : Gate 1) :
    ComputableInPolyTime (code₁ U) encPhaseGateCode (encSilentOption encPhaseGateCode) :=
  (optionSome encPhaseGateCode).comp (computableInPolyTime_gateCodeAt U fun i => by
    fin_cases i
    exact polyTime_target)

private theorem polyTime_code₂ (U : Gate 2) :
    ComputableInPolyTime (code₂ U) encPhaseGateCode (encSilentOption encPhaseGateCode) :=
  (optionSome encPhaseGateCode).comp (computableInPolyTime_gateCodeAt U fun i => by
    fin_cases i
    · exact polyTime_control 0
    · exact polyTime_target)

private theorem polyTime_code₃ (U : Gate 3) :
    ComputableInPolyTime (code₃ U) encPhaseGateCode (encSilentOption encPhaseGateCode) :=
  (optionSome encPhaseGateCode).comp (computableInPolyTime_gateCodeAt U fun i => by
    fin_cases i
    · exact polyTime_control 0
    · exact polyTime_control 1
    · exact polyTime_target)

/-- The pinned gate decoder has a finite set of elementary gates. Validate the operand shape and
distinctness in polynomial time, then use the corresponding fixed gate's canonical code. -/
theorem computableInPolyTime_canonicalGateCode? :
    ComputableInPolyTime canonicalGateCode? encPhaseGateCode (encSilentOption encPhaseGateCode) := by
  have hp : ComputableInPolyTime PhaseGateCode.isPhase encPhaseGateCode encBool := by fun_prop
  have hh : ComputableInPolyTime (fun c => c.gate.isHadamard) encPhaseGateCode encBool := by fun_prop
  have hlen (n : ℕ) := (length_list' polyTime_controls).decide_eq' (const n)
  have hd₀₁ := (polyTime_control 0).decide_ne (polyTime_control 1)
  have hd₀ := (polyTime_control 0).decide_ne polyTime_target
  have hd₁ := (polyTime_control 1).decide_ne polyTime_target
  have hs : ComputableInPolyTime (fun c => decide (singleControl c)) encPhaseGateCode encBool :=
    decide_and (hlen 1) hd₀
  have hd : ComputableInPolyTime (fun c => decide (doubleControl c)) encPhaseGateCode encBool :=
    decide_and (hlen 2) (decide_and hd₀₁ (decide_and hd₀ hd₁))
  have hn : ComputableInPolyTime (fun _ : PhaseGateCode => none)
      encPhaseGateCode (encSilentOption encPhaseGateCode) := const none
  have hs₁ := hh.ite' (polyTime_code₁ (phase 1 true)) (polyTime_code₁ (phase 1 false))
  have hs₂ := hh.ite' (polyTime_code₂ (phase 2 true)) (polyTime_code₂ (phase 2 false))
  have hph := ite_decide (hlen 0) hs₁ (ite_decide hs hs₂ hn)
  have hhad := ite_decide (hlen 0) (polyTime_code₁ Gate.hadamard) hn
  have hX := ite_decide (hlen 0) (polyTime_code₁ Gate.not)
    (ite_decide hs (polyTime_code₂ Gate.cnot) (ite_decide hd (polyTime_code₃ Gate.toffoli) hn))
  have h : ComputableInPolyTime canonicalGateCodeImpl encPhaseGateCode (encSilentOption encPhaseGateCode) :=
    hp.ite' hph (hh.ite' hhad hX)
  rwa [funext canonicalGateCodeImpl_eq] at h

end QromOT.BatchOT.Global.CertifiedGate
