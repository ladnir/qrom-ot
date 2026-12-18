import QromOT.Grouped.HonestClock

/-! # The simulator mirrors the public schedule on dummy inputs -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 340000
variable {P : Params} {S : Shape P}

namespace PublicRun
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype


def zeroed : Clock P → Clock P
  | .start m c => .start (m.map fun _ => 0) (c.map fun _ => 0)
  | .keys m c => .keys (m.map fun _ => 0) (c.map fun _ => 0)
  | .replied m c => .replied (m.map fun _ => 0) (c.map fun _ => 0)
  | .corrected m _ => .corrected (m.map fun _ => 0) 0
  | .sent .. => .sent 0 0
  | .done .. => .done 0 0

def refresh (x : Clock P) (st : S.Memory) : S.Memory :=
  {st with pairs := if x.ideal.senderMsgs.isSome then some 0 else none
           choice := if x.ideal.receiverChoice.isSome then some 0 else none}

variable (T : S.Table) (r : S.Receiver) (s : S.Sender) (x : Clock P)
def shadow := memory T r s (zeroed x)

theorem refresh_shadow : refresh x (shadow T r s x) = shadow T r s x := by
  rcases x with ⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> rfl

theorem refresh_party (j : Fin 2) (v : BatchInput P) (m : S.Memory)
    (hm : refresh x m = shadow T r s x) :
    let y := accept (inputStep j v x.ideal).2 x
    refresh y m = shadow T r s y := by
  dsimp only
  have e (y : Clock P) : refresh y m = refresh y (shadow T r s x) :=
    by exact (show refresh y (refresh x m) = refresh y (shadow T r s x) from congrArg (refresh y) hm)
  rw [e]
  rcases x with ⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> fin_cases j <;> cases v <;> rfl

theorem next_zeroed (q : S.Schedule) : next q (zeroed x) = zeroed (next q x) := by
  cases q with
  | deliver j => fin_cases j <;> rcases x with ⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> rfl
  | _ => rfl

theorem notice_zeroed (F : Book S) (q : S.Schedule) :
    notice F q (zeroed x) = notice (hidden F) q x := by
  cases q with
  | read => cases x <;> rfl
  | inject => rfl
  | deliver j => fin_cases j <;> rcases x with ⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_|_⟩|⟨_|_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> rfl

variable {Sid : Type} [DecidableEq Sid] (sid : Sid) (g : State Sid S.Value) [LocalCodec S.codec]

theorem mirror (q : S.Schedule) (m : S.Memory) (hm : refresh x m = shadow T r s x)
    (hg : localTable sid g = T) (hc : Correct T r s) :
    Sim.Executes sid ∅ (x.ideal,g) (Sim.honest q m)
      (notice (hidden (realBook T r s)) q x,shadow T r s (next q x))
      ((next q x).ideal,g) := by
  have step : Reads.Returns (localTable sid g) (network ∅ q (refresh x m))
      (notice (hidden (realBook T r s)) q x,shadow T r s (next q x)) := by
    rw [hg,hm]
    have he := network_returns T ∅ q (shadow T r s x)
    unfold shadow at *
    rwa [network_step T r s hc,notice_zeroed,next_zeroed] at he
  unfold Sim.honest
  refine Sim.ready.bind ((Sim.reads step).bind ?_)
  have ph : m.phase = (shadow T r s x).phase := by
    change (refresh x m).phase = _
    exact congrArg Memory.phase hm
  dsimp only
  rw [ph]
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

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
