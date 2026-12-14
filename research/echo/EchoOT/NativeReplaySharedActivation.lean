module

public import EchoOT.NativeReplayInstruction
public import EchoOT.NativeReplayReference
import all EchoOT.NativeReplaySignature

/-!
# A native activation between common-carrier continuations

Every controller activation fits the session signature and common width.
The continuation receives the actual native output token and the same
canonical memory layout that the activation started with.
-/

public section

namespace EchoOT.NativeReplaySharedActivation

open Cslib.Quantum NativeReplaySignature NativeReplayInstruction NativeReplayTimeline
open NativeReplayFixedActivation CircuitSchedule LocalUC Finset
open scoped BigOperators

variable {O : Oracle} {n W : ℕ} {R B : Type} [Fintype R]
variable (fits : O.addressWidth n + O.answerWidth n ≤ W)

abbrev Space (R : Type) [Fintype R] :=
  Hybrid.Registers (O.Address n) (O.answerWidth n) (CommonWork O n fits R)

abbrev Timeline (R B : Type) [Fintype R] :=
  Script (O.Address n) (CommonWork O n fits R) (LocalUC.Bits W) (O.answerWidth n) B

variable (C : Controller O) (x : Word)
variable (room : (CircuitPort.Description C.circuit n x).width ≤ W)

abbrev rawFit := (nativeFit C.circuit n x).trans room

def token (o : C.Outcome n x) : LocalUC.Bits W :=
  fun i => if h : i.val < (CircuitPort.Description C.circuit n x).outputWidth then o ⟨i.val,h⟩ else false

theorem token_eq (o : C.Outcome n x) :
    token C x (W := W) o = glue (Fin.castLEEmb (outputCap C.circuit n x room)) o (fun _ => false) := by
  funext i
  by_cases h : i.val < (CircuitPort.Description C.circuit n x).outputWidth
  · have atIndex : i = Fin.castLEEmb (outputCap C.circuit n x room) ⟨i.val,h⟩ := Fin.ext rfl
    rw [atIndex, glue_apply_emb]
    simp [token, h]
  · rw [glue_of_not]
    · simp [token,h]
    · intro j eq
      exact h (Fin.ext_iff.mp eq ▸ j.isLt)

noncomputable def activation (next : LocalUC.Bits W → Timeline fits R B) : Timeline fits R B :=
  let a := C.query_width n x.length
  let b := C.answer_width n x.length
  scriptTransport a b (rawFit C x room) fits <|
    NativeReplayInstruction.activation C.circuit n x room (controllerPlan C n x room)
      (fun word => scriptTransport a.symm b.symm fits (rawFit C x room) (next word))

theorem within (next : LocalUC.Bits W → Timeline fits R B)
    (fuel : ℕ) (enough : ∀ word, (next word).within fuel) :
    (activation fits C x room next).within ((CircuitPort.Description C.circuit n x).instructions.length + fuel + 2) := by
  unfold activation
  rw [scriptTransport_within]
  apply activation_within
  intro word
  rw [scriptTransport_within]
  exact enough word

theorem every (next : LocalUC.Bits W → Timeline fits R B) (p : B → Prop)
    (holds : ∀ word, (next word).every p) : (activation fits C x room next).every p := by
  unfold activation
  rw [scriptTransport_every]
  apply activation_every
  intro word
  rw [scriptTransport_every]
  exact holds word

open scoped Classical in
theorem evaluate (next : LocalUC.Bits W → Timeline fits R B)
    (H : O.Table n) (read : B → Space fits R → ℝ) (zero : ∀ b, read b 0 = 0)
    (mem : C.workspace n ≤ W) (v : EuclideanSpace ℂ (R × C.Memory n)) :
    (activation fits C x room next).evaluate (sessionTable O n H) read (commonMemory (O := O) (n := n) (R := R) fits mem v) =
      ∑ o : C.Outcome n x, (next (token C x (W := W) o)).evaluate (sessionTable O n H) read
        (commonMemory (O := O) (n := n) fits mem (C.branch n x H o v)) := by
  classical
  let encoded := sessionTable O n H
  let a := C.query_width n x.length
  let b := C.answer_width n x.length
  let small := rawFit C x room
  let prior := controllerMemory C n x room v
  let trim := fun word => scriptTransport a.symm b.symm fits small (next word)
  let lifted := fun p (u : NativeReplayWidth.PaddedRegisters (R := R) C.circuit n x room) =>
    read p (transportState a b small fits u)
  have canonical : commonMemory (O := O) (n := n) (R := R) fits mem v = transportState a b small fits prior :=
    (fixedMemory_common C n x room mem v).symm
  change (scriptTransport a b small fits
    (NativeReplayInstruction.activation C.circuit n x room (controllerPlan C n x room) trim)).evaluate
    encoded read _ = _
  rw [canonical, scriptTransport_evaluate, table_eq, activation_evaluate]
  let cap := outputCap C.circuit n x room
  let test (q : C.Outcome n x) :=
    (next (token C x (W := W) q)).evaluate encoded read (commonMemory (O := O) (n := n) fits mem (C.branch n x H q v))
  calc
    _ = ∑ word : LocalUC.Bits W, if AgreeOff (Fin.castLEEmb cap) word (fun _ => false) then
        test (word ∘ Fin.castLEEmb cap) else 0 := by
      apply sum_congr rfl
      intro word _
      let u := MeasuredQueries.branch (NativeReplay.measuredTable C n x H) prior
        (program (R := R) C.circuit n x room (controllerPlan C n x room)) (trace ((),()) _,word)
      have correct := scriptTransport_evaluate a b small fits (trim word) encoded read u
      rw [show scriptTransport a b small fits (trim word) = next word from
        scriptTransport_reverse a b small fits (next word), table_eq] at correct
      change (trim word).evaluate (NativeReplay.measuredTable C n x H) lifted u = _
      rw [← correct]
      have branch := program_controller C n x room H v word
      change u = _ at branch
      rw [branch]
      by_cases clean : AgreeOff (Fin.castLEEmb cap) word (fun _ => false)
      · rw [ite_eq_left clean, ite_eq_left clean]
        have exactWord : token C x (W := W) (word ∘ Fin.castLEEmb cap) = word := by
          rw [token_eq C x room, glue_comp_of_agreeOff clean]
        simp only [test, exactWord]
        rw [← fixedMemory_common C n x room mem]
        rfl
      · rw [ite_eq_right clean, ite_eq_right clean, transport_zero]
        exact scriptTransport_zero fits (next word) encoded read zero
    _ = _ := sum_agreeOff_comp (Fin.castLEEmb cap) (fun _ => false) test

end EchoOT.NativeReplaySharedActivation
