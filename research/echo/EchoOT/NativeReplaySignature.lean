module

public import EchoOT.NativeReplayFixedActivation
import all EchoOT.NativeReplayFixedActivation
import all EchoOT.NativeReplayMeasured
import all EchoOT.LocalUC

/-!
# Common oracle wire signature on the padded carrier

Both controllers use the session oracle's address and answer widths.
Their generated descriptions supply the arithmetic equalities identifying
those widths. Transporting an activation across those equalities leaves
every query slot and every emitted branch intact.
-/

public section

namespace EchoOT.NativeReplaySignature

open Cslib.Quantum CircuitSchedule MeasuredQueries LocalUC

section Transport

variable {a b a' b' W : ℕ} {R : Type} [Fintype R]
variable (addr : a = a') (resp : b = b') (before : a + b ≤ W) (after : a' + b' ≤ W)

def transportSchedule {T : Type} [Fintype T] (p : Sched (R := R) before T) :
    Sched (R := R) after T := by
  subst a' b'
  exact p

def transportState (v : Hybrid.Registers (CircuitSchedule.Bits a) b (Work (R := R) before)) :
    Hybrid.Registers (CircuitSchedule.Bits a') b' (Work (R := R) after) := by
  subst a' b'
  exact v

def transportTable (H : CircuitSchedule.Bits a' → BitVec b') :
    CircuitSchedule.Bits a → BitVec b :=
  fun x => (Equiv.cast (congrArg BitVec resp.symm)) (H (x ∘ (finCongr addr).symm))

theorem transport_queries {T : Type} [Fintype T] (p : Sched (R := R) before T) :
    queries (transportSchedule addr resp before after p) = queries p := by
  subst a' b'
  rfl

theorem transport_branch {T : Type} [Fintype T] (p : Sched (R := R) before T)
    (H : CircuitSchedule.Bits a' → BitVec b')
    (v : Hybrid.Registers (CircuitSchedule.Bits a) b (Work (R := R) before)) (t : T) :
    branch H (transportState addr resp before after v) (transportSchedule addr resp before after p) t =
      transportState addr resp before after (branch (transportTable addr resp H) v p t) := by
  subst a' b'
  rfl

theorem transport_zero :
    transportState (R := R) addr resp before after 0 = 0 := by
  subst a' b'
  rfl

theorem transport_norm (v : Hybrid.Registers (CircuitSchedule.Bits a) b (Work (R := R) before)) :
    ‖transportState addr resp before after v‖ = ‖v‖ := by
  subst a' b'
  rfl

theorem transport_relabel (v : EuclideanSpace ℂ (R × CircuitSchedule.Bits W)) :
    transportState addr resp before after (relabel (Fin.castLEEmb before) v) =
      relabel (Fin.castLEEmb after) v := by
  subst a' b'
  rfl

end Transport

section Controller

open NativeReplayFixedActivation

variable {O : Oracle} (C : Controller O) (n : ℕ) (x : Word)
variable {R : Type} [Fintype R] {W : ℕ}
variable (room : (CircuitPort.Description C.circuit n x).width ≤ W)

abbrev CommonWork (O : Oracle) (n : ℕ) (fits : O.addressWidth n + O.answerWidth n ≤ W) (R : Type) :=
  RawWorkspace (Fin.castLEEmb fits) R

abbrev commonFit : O.addressWidth n + O.answerWidth n ≤ W := by
  rw [← C.query_width n x.length, ← C.answer_width n x.length]
  exact (nativeFit C.circuit n x).trans room

def sessionTable (O : Oracle) (n : ℕ) (H : O.Table n) :
    O.Address n → BitVec (O.answerWidth n) :=
  fun a => CircuitSchedule.responseEquiv _ (O.encode n a (H a))

private theorem encode_cast {a b : ℕ} (h : a = b) (z : LocalUC.Bits b) :
    Equiv.cast (congrArg BitVec h.symm) (CircuitSchedule.responseEquiv _ z) =
      CircuitSchedule.responseEquiv _ (z ∘ finCongr h) := by
  cases h
  rfl

theorem table_eq (H : O.Table n) :
    transportTable (C.query_width n x.length) (C.answer_width n x.length) (sessionTable O n H) =
      NativeReplay.measuredTable C n x H := by
  funext a
  unfold transportTable sessionTable NativeReplay.measuredTable Controller.table
  exact encode_cast (C.answer_width n x.length) _

abbrev sharedSchedule (T : Type) [Fintype T] :=
  Schedule (O.Address n) (O.answerWidth n) (CommonWork O n (commonFit C n x room) R) T

noncomputable def fixedProgram : sharedSchedule (R := R) C n x room
    (Outcomes (W := W) C.circuit n x) :=
  transportSchedule (C.query_width n x.length) (C.answer_width n x.length)
    _ (commonFit C n x room) (program C.circuit n x room (controllerPlan C n x room))

noncomputable def fixedMemory (v : EuclideanSpace ℂ (R × C.Memory n)) :
    Hybrid.Registers (O.Address n) (O.answerWidth n) (CommonWork O n (commonFit C n x room) R) :=
  transportState (C.query_width n x.length) (C.answer_width n x.length)
    _ (commonFit C n x room) (controllerMemory C n x room v)

/-- In the common carrier the memory encoding is independent of the next
input word. It uses only the fixed controller width. -/
noncomputable def commonMemory {m : ℕ} (fits : O.addressWidth n + O.answerWidth n ≤ W)
    (mem : m ≤ W) (v : EuclideanSpace ℂ (R × LocalUC.Bits m)) :
    Hybrid.Registers (O.Address n) (O.answerWidth n) (CommonWork O n fits R) :=
  relabel (Fin.castLEEmb fits) (joint (embedState (Fin.castLEEmb mem) (fun _ => false)) v)

private theorem cast_memory {m p : ℕ} (h : p = m) (fits : p ≤ W) (mem : m ≤ W)
    (v : EuclideanSpace ℂ (R × LocalUC.Bits m)) :
    joint (embedState (Fin.castLEEmb fits) (fun _ => false))
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        ((Equiv.refl R).prodCongr (Equiv.arrowCongr (finCongr h).symm (Equiv.refl Bool))) v) =
      joint (embedState (Fin.castLEEmb mem) (fun _ => false)) v := by
  subst p
  rfl

theorem fixedMemory_common (mem : C.workspace n ≤ W) (v : EuclideanSpace ℂ (R × C.Memory n)) :
    fixedMemory C n x room v = commonMemory (O := O) (n := n) (commonFit C n x room) mem v := by
  unfold fixedMemory controllerMemory canonicalState order controllerPlan controllerCanonical controllerInput
    Controller.inputOrder commonMemory
  rw [transport_relabel]
  congr 1
  exact cast_memory (C.input_width n x.length) _ mem v

theorem fixedProgram_queries : queries (fixedProgram (R := R) C n x room) =
    (CircuitPort.Description C.circuit n x).instructions.queryCount := by
  rw [fixedProgram, transport_queries, program_queries]

open scoped Classical in
theorem fixedProgram_branch (H : O.Table n) (v : EuclideanSpace ℂ (R × C.Memory n))
    (word : LocalUC.Bits W) :
    branch (sessionTable O n H) (fixedMemory C n x room v)
      (fixedProgram (R := R) C n x room) (trace ((),()) _,word) =
      if AgreeOff (Fin.castLEEmb (outputCap C.circuit n x room)) word (fun _ => false) then
        fixedMemory C n x room
          (C.branch n x H (word ∘ Fin.castLEEmb (outputCap C.circuit n x room)) v)
      else 0 := by
  unfold fixedMemory fixedProgram
  rw [transport_branch, table_eq, program_controller]
  split <;> simp only [transport_zero]

end Controller

end EchoOT.NativeReplaySignature
