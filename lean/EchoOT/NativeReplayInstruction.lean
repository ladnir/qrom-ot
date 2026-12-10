module

public import EchoOT.NativeReplayTimeline
public import EchoOT.NativeReplaySignature
import all EchoOT.CircuitSchedule
import all EchoOT.NativeReplayWidth
import all EchoOT.NativeReplayFixedActivation
import all EchoOT.NativeReplaySignature

/-!
# Native activation instructions in an adaptive timeline

An activation first loads its input, executes the generated instruction
list, and emits its measured command. The timeline may resume with a
different native layout after each possible command.
-/

public section

namespace EchoOT.NativeReplayInstruction

open Cslib.Quantum CircuitSchedule MeasuredQueries NativeReplayTimeline NativeReplayFixedActivation
open scoped BigOperators

variable {a b m W : ℕ} {R B : Type} [Fintype R]
variable (fit : a + b ≤ m) (cap : m ≤ W)

abbrev Wide := NativeReplayWidth.PadWork (R := R) fit cap
abbrev ScriptFor (B : Type) := Script (Bits a) (Wide (R := R) fit cap) (Bits W) b B

/-- Interpret the real instruction codes as distinct local or coherent
positions. No oracle table is captured by a local gate. -/
@[expose] noncomputable def codes :
    OracleCircuit → ScriptFor (R := R) fit cap B → ScriptFor (R := R) fit cap B
  | [], next => next
  | .gate g :: rest, next =>
    .localStep (placed (fit.trans cap) ((g.toPlacedGate? m).map (PlacedGate.mapWires (Fin.castLEEmb cap))))
      (codes rest next)
  | .query :: rest, next => .oracle some (fun _ => 0) (codes rest next)

theorem codes_within (ops : OracleCircuit) (next : ScriptFor (R := R) fit cap B) (fuel : ℕ)
    (enough : next.within fuel) :
    (codes fit cap ops next).within (ops.length + fuel) := by
  induction ops with
  | nil =>
    change next.within (0 + fuel)
    simpa only [zero_add] using enough
  | cons h t ih =>
    cases h <;>
      simpa only [codes, List.length_cons, Nat.succ_add, Script.within] using ih

theorem codes_every (ops : OracleCircuit) (next : ScriptFor (R := R) fit cap B) (p : B → Prop)
    (holds : next.every p) : (codes fit cap ops next).every p := by
  induction ops with
  | nil => exact holds
  | cons op rest ih => cases op <;> exact ih

theorem codes_evaluate {T : Type} [Fintype T]
    (p : NativeReplayWidth.PadSchedule (R := R) fit cap T)
    (ops : OracleCircuit) (next : ScriptFor (R := R) fit cap B)
    (H : Bits a → BitVec b) (read : B → NativeReplayWidth.PadRegs (R := R) fit cap → ℝ)
    (v : NativeReplayWidth.PadRegs (R := R) fit cap) (t : T) :
    (codes fit cap ops next).evaluate H read (branch H v p t) =
      next.evaluate H read (branch H v (NativeReplayWidth.append fit cap p ops) (trace t ops.length)) := by
  induction ops generalizing T with
  | nil => rfl
  | cons h tail ih =>
    have cut := ih (NativeReplayWidth.instruction fit cap p h) (t,())
    cases h with
    | gate g =>
      simp only [NativeReplayWidth.instruction, MeasuredQueries.branch, keep_residual] at cut
      exact cut
    | query =>
      have table : DomainQuery.table some (fun _ => 0) H = H := rfl
      simp only [NativeReplayWidth.instruction, MeasuredQueries.branch, keep_residual,
        LinearIsometry.id_apply] at cut
      simp only [codes, Script.evaluate, table]
      exact cut

section Activation

variable (F : UniformOracleCircuitFamily) (n : ℕ) (x : List Bool)
variable (room : (CircuitPort.Description F n x).width ≤ W) (P : Plan F n x W room)

noncomputable def activation
    (next : Bits W → ScriptFor (R := R) (nativeFit F n x) room B) :
    ScriptFor (R := R) (nativeFit F n x) room B :=
  .localStep (enter F n x room P)
    (codes (nativeFit F n x) room (CircuitPort.Description F n x).instructions
      (.observe (exit F n x room P) next))

theorem activation_within
    (next : Bits W → ScriptFor (R := R) (nativeFit F n x) room B)
    (fuel : ℕ) (enough : ∀ word, (next word).within fuel) :
    (activation F n x room P next).within ((CircuitPort.Description F n x).instructions.length + fuel + 2) := by
  have rest := codes_within (nativeFit F n x) room (CircuitPort.Description F n x).instructions
    (.observe (exit F n x room P) next) (fuel+1) enough
  rw [← Nat.add_assoc] at rest
  exact rest

theorem activation_every (next : Bits W → ScriptFor (R := R) (nativeFit F n x) room B) (p : B → Prop)
    (holds : ∀ word, (next word).every p) : (activation F n x room P next).every p :=
  codes_every _ _ _ _ p holds

/-- Continuation on each padded token receives the exact output branch of
the corresponding native activation. -/
theorem activation_evaluate
    (next : Bits W → ScriptFor (R := R) (nativeFit F n x) room B)
    (H : NativeAddress F n x → BitVec (CircuitPort.Description F n x).responseWidth)
    (read : B → NativeReplayWidth.PaddedRegisters (R := R) F n x room → ℝ)
    (v : NativeReplayWidth.PaddedRegisters (R := R) F n x room) :
    (activation F n x room P next).evaluate H read v =
      ∑ word, (next word).evaluate H read
        (branch H v (program (R := R) F n x room P) (trace ((),()) _,word)) := by
  let prior : NativeReplayWidth.PadSchedule (R := R) (nativeFit F n x) room (Unit × Unit) :=
    .localStep .start fun _ => keep (enter F n x room P)
  have init : branch H v prior ((),()) = enter F n x room P v := by
    simp [prior, MeasuredQueries.branch, keep_residual]
  unfold activation
  rw [Script.evaluate, ← init, codes_evaluate]
  rfl

end Activation

section Transport

open NativeReplaySignature

variable {a' b' : ℕ} (ha : a = a') (hb : b = b') (before : a+b ≤ W) (after : a'+b' ≤ W)

def scriptTransport (p : Script (Bits a) (Work (R := R) before) (Bits W) b B) :
    Script (Bits a') (Work (R := R) after) (Bits W) b' B := by
  subst a' b'
  exact p

theorem scriptTransport_within (p : Script (Bits a) (Work (R := R) before) (Bits W) b B) (fuel : ℕ) :
    (scriptTransport ha hb before after p).within fuel = p.within fuel := by
  subst a' b'
  rfl

theorem scriptTransport_every (p : Script (Bits a) (Work (R := R) before) (Bits W) b B) (q : B → Prop) :
    (scriptTransport ha hb before after p).every q = p.every q := by
  subst a' b'
  rfl

theorem scriptTransport_evaluate (p : Script (Bits a) (Work (R := R) before) (Bits W) b B)
    (H : Bits a' → BitVec b') (read : B → Hybrid.Registers (Bits a') b' (Work (R := R) after) → ℝ)
    (v : Hybrid.Registers (Bits a) b (Work (R := R) before)) :
    (scriptTransport ha hb before after p).evaluate H read (transportState ha hb before after v) =
      p.evaluate (transportTable ha hb H) (fun x u => read x (transportState ha hb before after u)) v := by
  subst a' b'
  rfl

theorem scriptTransport_reverse (p : Script (Bits a') (Work (R := R) after) (Bits W) b' B) :
    scriptTransport ha hb before after (scriptTransport ha.symm hb.symm after before p) = p := by
  subst a' b'
  rfl

theorem scriptTransport_zero (p : Script (Bits a) (Work (R := R) before) (Bits W) b B)
    (H : Bits a → BitVec b) (read : B → Hybrid.Registers (Bits a) b (Work (R := R) before) → ℝ)
    (zero : ∀ b, read b 0 = 0) :
    p.evaluate H read 0 = 0 := by
  induction p <;> simp [Script.evaluate, *, map_zero]

end Transport

end EchoOT.NativeReplayInstruction
