module

public import EchoOT.Ideal
public import EchoOT.SplitEcho

/-!
# Connecting an extracted choice to the ideal OT

The split-echo controller can request a choice before the honest sender
has supplied its inputs. The functionality stores the choice until the
scheduler releases delivery. Only the resulting receiver reply is passed
back into the controller.
-/

public section

namespace EchoOT.Delivery

variable {C M : Type} [DecidableEq C]

/-- From flight three onward, with the sender input arriving after the echo.
The two messages enter the functionality on its sender port. -/
def finish (zero : M) (r₀ r₁ echo : C) (left right : M) :
    SplitEcho.Action M × SplitEcho.State C :=
  let first := SplitEcho.step zero (.awaitingEcho r₀ r₁) (.echo echo)
  match first.1 with
  | .request b =>
    let s := (Ideal.inputStep 1 (.choose b) (Ideal.initial M {1})).2
    let s := (Ideal.inputStep 0 (.offer left right) s).2
    let s := (Ideal.scheduleStep .release s).2
    match (Ideal.inputStep 1 .poll s).1 with
    | some (.received value) => SplitEcho.step zero first.2 (.idealReply value)
    | _ => (.abort, .closed)
  | a => (a, first.2)

/-- For a unique match the simulator encrypts the selected ideal output
on the matching branch and zero on the opposite branch. -/
theorem unique_match_delivers (zero : M) (r₀ r₁ echo : C) (left right : M)
    (b : Bool) (h : SplitEcho.extract r₀ r₁ echo = some b) :
    finish zero r₀ r₁ echo left right =
      (if b then (.encryptPayloads zero right, .closed)
            else (.encryptPayloads left zero, .closed)) := by
  cases b <;> simp [finish, SplitEcho.step, h, SplitEcho.payloads,
    Ideal.initial, Ideal.inputStep, Ideal.scheduleStep, Ideal.readiness, Ideal.select]

/-- Varying the other input cannot change this part of the transcript. -/
theorem same_selected_input (zero : M) (r₀ r₁ echo : C) (l r l' r' : M)
    (b : Bool) (h : SplitEcho.extract r₀ r₁ echo = some b)
    (eqv : Ideal.select l r b = Ideal.select l' r' b) :
    finish zero r₀ r₁ echo l r = finish zero r₀ r₁ echo l' r' := by
  rw [unique_match_delivers zero r₀ r₁ echo l r b h,
      unique_match_delivers zero r₀ r₁ echo l' r' b h]
  cases b <;> simpa [Ideal.select] using eqv

theorem failed_match_aborts (zero : M) (r₀ r₁ echo : C) (left right : M)
    (h : SplitEcho.extract r₀ r₁ echo = none) :
    finish zero r₀ r₁ echo left right = (.abort, .closed) := by
  simp [finish, SplitEcho.step, h]

end EchoOT.Delivery
