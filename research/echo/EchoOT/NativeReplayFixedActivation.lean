module

public import EchoOT.NativeReplayOutput
public import EchoOT.NativeReplayMeasured
import all EchoOT.CircuitSchedule
import all EchoOT.LocalUC
import all EchoOT.NativeReplayOutput

/-!
# A native activation on a common fixed-width register

Load the classically supplied input around canonical quantum memory,
execute the genuine gate codes on the original wires, and emit the
native output as a padded token. Every continuing branch restores the
canonical quantum memory and the external reference.
-/

public section

namespace EchoOT.NativeReplayFixedActivation

open Cslib.Quantum MeasuredQueries CircuitSchedule NativeReplayLayout

variable {R : Type} [Fintype R] {W : ℕ}

structure Plan (F : UniformOracleCircuitFamily) (n : ℕ) (x : List Bool) (W : ℕ)
    (cap : (CircuitPort.Description F n x).width ≤ W) where
  remaining : NativeReplayOutput.Off (CircuitPort.replyWires F n x) ≃
    Fin (CircuitPort.Description F n x).quantumInputWidth
  canonical : Fin (CircuitPort.Description F n x).quantumInputWidth ↪ Fin W
  load : Equiv.Perm (Fin W)
  load_places : ∀ i, load (canonical i) = inputWires F n x cap i
  restore : Equiv.Perm (Fin W)
  restore_places : ∀ i, restore (canonical i) =
    NativeReplayOutput.paddedMemory (CircuitPort.replyWires F n x) remaining cap i

variable (F : UniformOracleCircuitFamily) (n : ℕ) (x : List Bool)
variable (cap : (CircuitPort.Description F n x).width ≤ W) (P : Plan F n x W cap)

abbrev Registers := NativeReplayWidth.PaddedRegisters (R := R) F n x cap
abbrev Schedule (T : Type) [Fintype T] :=
  NativeReplayWidth.PadSchedule (R := R) (nativeFit F n x) cap T
abbrev Chronology := Trace (Unit × Unit) (CircuitPort.Description F n x).instructions.length
abbrev Outcomes := Chronology F n x × Bits W

noncomputable abbrev order :
    EuclideanSpace ℂ (R × Bits W) ≃ₗᵢ[ℂ] Registers (R := R) F n x cap :=
  relabel (Fin.castLEEmb (NativeReplayWidth.wireFit (nativeFit F n x) cap))

noncomputable def canonicalState (v : EuclideanSpace ℂ (R × CircuitPort.InputLabel F n x)) :
    Registers (R := R) F n x cap :=
  order F n x cap (joint (embedState P.canonical (fun _ => false)) v)

noncomputable def enter :
    Registers (R := R) F n x cap →ₗᵢ[ℂ] Registers (R := R) F n x cap :=
  (order F n x cap).toLinearIsometry.comp <|
    (joint (move P.load (inputMask F n x cap)).toLinearIsometry).comp
      (order F n x cap).symm.toLinearIsometry

noncomputable def active : Schedule (R := R) F n x cap (Chronology F n x) :=
  NativeReplayWidth.append (nativeFit F n x) cap
    (.localStep .start fun _ => keep (enter (R := R) F n x cap P))
    (CircuitPort.Description F n x).instructions

abbrev outputCap := (F.wellFormed n x.length).output_le.trans cap

noncomputable def exit :
    Registers (R := R) F n x cap →ₗᵢ[ℂ] EuclideanSpace ℂ
      (Bits W × Basis (NativeAddress F n x) (CircuitPort.Description F n x).responseWidth
        (NativeReplayWidth.PaddedWork (R := R) F n x cap)) :=
  (InteractionReadout.recordIso (fun _ : Bits W => (order F n x cap).toLinearIsometry)).comp <|
    (widenOutcome (outputCap F n x cap)).comp <|
      (NativeReplayOutput.clear (CircuitPort.replyWires F n x) cap P.restore).comp
        (order F n x cap).symm.toLinearIsometry

/-- Exactly one native activation. Initialization and output handling use
no coherent query slots. -/
noncomputable def program : Schedule (R := R) F n x cap (Outcomes (W := W) F n x) :=
  .localStep (active (R := R) F n x cap P) (fun _ => exit (R := R) F n x cap P)

theorem program_queries : queries (program (R := R) F n x cap P) =
    (CircuitPort.Description F n x).instructions.queryCount := by
  unfold program active
  rw [MeasuredQueries.queries, NativeReplayWidth.append_queries]
  simp only [MeasuredQueries.queries, zero_add]

theorem active_state
    (H : NativeAddress F n x → BitVec (CircuitPort.Description F n x).responseWidth)
    (v : EuclideanSpace ℂ (R × CircuitPort.InputLabel F n x)) :
    (order F n x cap).symm (branch H (canonicalState F n x cap P v)
      (active (R := R) F n x cap P) (trace ((),()) _)) =
      NativeReplayWidth.embed cap (joint (F.run n x (nativeTable F n x H)) v) := by
  unfold active
  apply NativeReplayWidth.append_from_input
  simp only [MeasuredQueries.branch, keep_residual, enter, canonicalState]
  change order F n x cap (joint (move P.load (inputMask F n x cap)).toLinearIsometry
    ((order F n x cap).symm (order F n x cap (joint (embedState P.canonical (fun _ => false)) v)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, prepareNative F n x cap P.canonical P.load P.load_places]
  rfl

open scoped Classical in
/-- An admissible padded token returns exactly the actual native residual
on canonical memory. Every token with a nonzero overflow bit has weight zero. -/
theorem program_residual
    (H : NativeAddress F n x → BitVec (CircuitPort.Description F n x).responseWidth)
    (v : EuclideanSpace ℂ (R × CircuitPort.InputLabel F n x)) (word : Bits W) :
    branch H (canonicalState F n x cap P v) (program (R := R) F n x cap P) (trace ((),()) _,word) =
      if AgreeOff (Fin.castLEEmb (outputCap F n x cap)) word (fun _ => false) then
        canonicalState F n x cap P (ClassicalPort.residual (word ∘ Fin.castLEEmb (outputCap F n x cap))
          (NativeReplayOutput.read (CircuitPort.replyWires F n x) P.remaining
            (joint (F.run n x (nativeTable F n x H)) v)))
      else 0 := by
  unfold program exit
  rw [MeasuredQueries.branch]
  change ClassicalPort.residual word (InteractionReadout.recordIso _ _) = _
  rw [CircuitSchedule.recordIso_residual]
  change order F n x cap (ClassicalPort.residual word (widenOutcome (outputCap F n x cap)
    (NativeReplayOutput.clear (CircuitPort.replyWires F n x) cap P.restore
      ((order F n x cap).symm (branch H (canonicalState F n x cap P v)
        (active (R := R) F n x cap P) (trace ((),()) _)))))) = _
  rw [active_state, widenOutcome_residual]
  split
  · rw [NativeReplayOutput.clear_residual _ P.remaining cap P.canonical P.restore P.restore_places]
    rfl
  · exact map_zero _

section LocalController

open LocalUC

variable {O : Oracle} (C : Controller O) (κ : ℕ) (input : Word)
variable (room : (CircuitPort.Description C.circuit κ input).width ≤ W)

def controllerRemaining :
    NativeReplayOutput.Off (CircuitPort.replyWires C.circuit κ input) ≃
      Fin (CircuitPort.Description C.circuit κ input).quantumInputWidth :=
  (Controller.suffixWires C κ input).trans (finCongr (C.input_width κ input.length).symm)

def controllerCanonical :
    Fin (CircuitPort.Description C.circuit κ input).quantumInputWidth ↪ Fin W :=
  Fin.castLEEmb ((Nat.le_add_left _ (2 * κ + 1 + input.length)).trans
    ((C.circuit.wellFormed κ input.length).input_le.trans room))

/-- Each actual controller has the same canonical prefix for its private
memory across all capped input lengths. The reference is retained separately. -/
noncomputable def controllerPlan {O : Oracle} (C : Controller O) (n : ℕ) (x : Word)
    (cap : (CircuitPort.Description C.circuit n x).width ≤ W) :
    Plan C.circuit n x W cap := by
  classical
  let F := C.circuit
  let canonical := controllerCanonical C n x cap
  let rem := controllerRemaining C n x
  have enter := exists_move canonical (inputWires F n x cap)
  have leave := exists_move canonical (NativeReplayOutput.paddedMemory (CircuitPort.replyWires F n x) rem cap)
  exact ⟨rem, canonical, enter.choose, enter.choose_spec, leave.choose, leave.choose_spec⟩

noncomputable def controllerInput :
    EuclideanSpace ℂ (R × C.Memory κ) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (R × CircuitPort.InputLabel C.circuit κ input) :=
  Controller.inputOrder C κ input R

noncomputable def controllerMemory (v : EuclideanSpace ℂ (R × C.Memory κ)) :
    Registers (R := R) C.circuit κ input room :=
  canonicalState C.circuit κ input room (controllerPlan C κ input room)
    (controllerInput C κ input v)

theorem read_controller (H : O.Table κ) (v : EuclideanSpace ℂ (R × C.Memory κ))
    (o : C.Outcome κ input) :
    ClassicalPort.residual o
      (NativeReplayOutput.read (CircuitPort.replyWires C.circuit κ input) (controllerRemaining C κ input)
        (joint (C.circuit.run κ input (C.table κ input H)) (controllerInput C κ input v))) =
      controllerInput C κ input (C.branch κ input H o v) := by
  unfold Controller.branch
  rw [← CircuitSchedule.outputOrder_residual]
  ext ⟨r,t⟩
  change NativeReplayOutput.read (CircuitPort.replyWires C.circuit κ input) (controllerRemaining C κ input)
    (joint (C.circuit.run κ input (C.table κ input H)) (controllerInput C κ input v)) (o,r,t) = _
  rw [NativeReplayOutput.read_apply]
  unfold NativeReplayOutput.split controllerRemaining controllerInput Controller.inputOrder Controller.outputOrder
    CircuitSchedule.outputOrder
  rfl

open scoped Classical in
/-- Observable words and all retained controller amplitudes coincide with the
native branch after fixed-width entrance, gate interpretation and restore. -/
theorem program_controller (H : O.Table κ) (v : EuclideanSpace ℂ (R × C.Memory κ))
    (word : CircuitSchedule.Bits W) :
    branch (NativeReplay.measuredTable C κ input H) (controllerMemory C κ input room v)
      (program (R := R) C.circuit κ input room (controllerPlan C κ input room)) (trace ((),()) _,word) =
      if AgreeOff (Fin.castLEEmb (outputCap C.circuit κ input room)) word (fun _ => false) then
        controllerMemory C κ input room
          (C.branch κ input H (word ∘ Fin.castLEEmb (outputCap C.circuit κ input room)) v)
      else 0 := by
  unfold controllerMemory
  rw [program_residual, NativeReplay.nativeTable_measuredTable]
  split
  · simp only [controllerPlan, read_controller]
  · rfl

end LocalController

end EchoOT.NativeReplayFixedActivation
