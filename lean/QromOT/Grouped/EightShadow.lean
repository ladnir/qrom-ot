import QromOT.Grouped.EightSimulator
import QromOT.Grouped.EightDeliveryBound

/-! # The honest simulator uses only readiness flags and its own tapes -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite
open Cslib Protocol Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 900000
variable {S : Suite}

namespace Sim

def complete (a b : S.ReceiverPhase) (v : Suite.Step S) : Code S (Suite.Step S) := do
  match a,b with
  | .done _,_ => return v
  | _,.done .aborted =>
    signal .abort
    return v
  | _,.done (.delivered _) =>
    signal .deliver
    return v
  | _,_ => return v

def follow (a : S.ReceiverPhase) (p : Bool × Bool → S.Plan) : Code S S.Step := do
  let ready ← status
  let v ← read (p ready).code
  complete a v.2.rp v

theorem follow_exec {Sid : Type} [DecidableEq Sid] (sid : Sid) (w w' : World S Sid)
    (a : S.ReceiverPhase) (p : Bool × Bool → S.Plan) (v : S.Step)
    (he : (p (w.1.pairs.isSome,w.1.choice.isSome)).step (Encoding.localTable sid w.2) = v)
    (hc : Executes sid ∅ w (complete a v.2.rp v) v w') :
    Executes sid ∅ w (follow a p) v w' := by
  have ha := (p (w.1.pairs.isSome,w.1.choice.isSome)).runs (Encoding.localTable sid w.2)
  rw [he] at ha
  unfold follow
  refine ready.bind ?_
  exact (reads (w := w) (sid := sid) (C := ∅) ha).bind
    (k := fun x => complete a x.2.rp x) hc

/-- Both honest. Run the real local schedule on zero inputs, supplied only
when the corresponding ideal inputs are present. The ideal output is released
at the same point as the simulated receiver's output. -/
def honest (q : S.Schedule) (m : Suite.Memory S) : Code S (Suite.Step S) :=
  follow m.rp fun ready =>
  let fresh := {m with pairs := if ready.1 then some 0 else none,
                       choice := if ready.2 then some 0 else none}
  network ∅ q fresh

end Sim
namespace Encoding.Honest

def hidden (F : Script S) : Script S :=
  ⟨F.key,F.response,fun _ => F.third 0,fun _ _ => F.last 0 0⟩

def zeroed : Clock S → Clock S
  | .start m c => .start (m.map fun _ => 0) (c.map fun _ => 0)
  | .keys m c => .keys (m.map fun _ => 0) (c.map fun _ => 0)
  | .replied m c => .replied (m.map fun _ => 0) (c.map fun _ => 0)
  | .corrected m _ => .corrected (m.map fun _ => 0) 0
  | .sent .. => .sent 0 0
  | .done .. => .done 0 0

def refresh (x : Clock S) (st : S.Memory) : S.Memory :=
  {st with pairs := if x.ideal.pairs.isSome then some 0 else none
           choice := if x.ideal.choice.isSome then some 0 else none}

variable (T : S.Book) (r : S.TapeR) (s : S.TapeS) (x : Clock S)
def shadow := memory T r s (zeroed x)

theorem refresh_shadow : refresh x (shadow T r s x) = shadow T r s x := by
  rcases x with ⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> rfl

theorem refresh_party (j : Fin 2) (v : S.Request) (m : S.Memory)
    (hm : refresh x m = shadow T r s x) :
    let y := accept (inputStep j v x.ideal).2 x
    refresh y m = shadow T r s y := by
  dsimp only
  have e (y : Clock S) : refresh y m = refresh y (shadow T r s x) :=
    by exact (show refresh y (refresh x m) = refresh y (shadow T r s x) from congrArg (refresh y) hm)
  rw [e]
  rcases x with ⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> fin_cases j <;> cases v <;> rfl

theorem next_zeroed (q : S.Schedule) : next q (zeroed x) = zeroed (next q x) := by
  cases q with
  | deliver j => fin_cases j <;> rcases x with ⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> rfl
  | _ => rfl

theorem notice_zeroed (F : Script S) (q : S.Schedule) :
    notice F q (zeroed x) = notice (hidden F) q x := by
  cases q with
  | read => cases x <;> rfl
  | inject => rfl
  | deliver j => fin_cases j <;> rcases x with ⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> rfl

variable {Sid : Type} [DecidableEq Sid] (sid : Sid) (g : State Sid S.Value)

theorem complete_shadow (q : S.Schedule) (v : S.Step) :
    Sim.Executes sid ∅ (x.ideal,g)
      (Sim.complete (shadow T r s x).rp (shadow T r s (next q x)).rp v)
      v ((next q x).ideal,g) := by
  cases q with
  | read => cases x <;> exact Sim.done _
  | inject => cases x <;> exact Sim.done _
  | deliver j =>
    fin_cases j
    · cases x with
      | corrected m b => cases m <;> exact Sim.done _
      | _ => exact Sim.done _
    · cases x with
      | replied m c => cases c <;> exact Sim.done _
      | sent => exact (Sim.release .deliver).bind (Sim.done _)
      | _ => exact Sim.done _



theorem mirror_step (q : S.Schedule) (m : S.Memory) (v : S.Step)
    (y : Clock S) (he : (network ∅ q (refresh x m)).step (localTable sid g) = v)
    (hc : Sim.Executes sid ∅ (x.ideal,g) (Sim.complete m.rp v.2.rp v) v (y.ideal,g)) :
    Sim.Executes sid ∅ (x.ideal,g) (Sim.honest q m) v (y.ideal,g) := by
  unfold Sim.honest
  apply Sim.follow_exec
  · exact he
  · exact hc

theorem mirror (q : S.Schedule) (m : S.Memory) (hm : refresh x m = shadow T r s x)
    (hg : localTable sid g = T) (hc : Good T r s) :
    Sim.Executes sid ∅ (x.ideal,g) (Sim.honest q m)
      (notice (hidden (script T r s)) q x,shadow T r s (next q x))
      ((next q x).ideal,g) := by
  refine mirror_step x sid g q m _ (next q x) ?_ ?_
  · rw [hg,hm]
    unfold shadow
    rw [network_step T r s hc,notice_zeroed,next_zeroed]
  · have ph : m.rp = (shadow T r s x).rp := by
      change (refresh x m).rp = _
      exact congrArg Memory.rp hm
    rw [ph]
    exact complete_shadow T r s x sid g q _

end Encoding.Honest
end QromOT.BatchOT.Grouped.Eight.Suite
