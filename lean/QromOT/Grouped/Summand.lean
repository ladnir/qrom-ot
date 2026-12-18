import QromOT.Grouped.History
/-! # Localizing a distinguishing probability to a classical decision -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)


def score (v : Log S → S.Table) (f : Strategy S) : ℝ :=
  (play sid E Y ρ g v f true).toReal

variable {Ω : Type} [DecidableEq Ω] (track : Log S → Option Ω)

def part (j : Option Ω) (v : Log S → S.Table) (f : Strategy S) : ℝ :=
  (E.piece sid v (action f) Y {} g ρ track j true).toReal

theorem score_sum [Fintype Ω] (v : Log S → S.Table) (f : Strategy S) :
    score sid E Y ρ g v f = ∑ j, part sid E Y ρ g track j v f :=
  E.partition sid v (action f) Y {} g ρ track

theorem part_eq (mon : ∀ x y, Progress x y → track x = none ∨ track x = track y)
    {j : Option Ω} {v w : Log S → S.Table} {f f' : Strategy S}
    (ht : ∀ x, track x = none ∨ track x = j → v x = w x)
    (ho : ∀ x, track x = none ∨ track x = j → outbox f x.stage = outbox f' x.stage) :
    part sid E Y ρ g track j v f = part sid E Y ρ g track j w f' := by
  have back (i x) (h : track (action f i x).2 = none ∨ track (action f i x).2 = j) :
      track x = none ∨ track x = j := by
    rcases mon x _ (progresses f i x) with h'|h'
    · exact .inl h'
    · rw [h']; exact h
  unfold part
  rw [piece_congr E sid v w (action f) (action f') track j
    (fun x => track x = none ∨ track x = j) (fun _ h => .inr h) back Y {} g ρ ht
    (step_state f f') (fun i x h => congrArg Prod.fst (step_eq _ _ _ _ (ho _ h)))]

theorem key_eq {j : Option S.First} {T : S.Table} {V V' : S.First → S.Table}
    {D D' : S.First → P.Pairs → Correction P → S.Table} {f f' : Strategy S}
    (h : ∀ k, some k = j → V k = V' k ∧ D k = D' k ∧ f.first k = f'.first k ∧ f.last k = f'.last k) :
    part sid E Y ρ g keyOf j (view T V D) f =
      part sid E Y ρ g keyOf j (view T V' D') f' := by
  apply part_eq sid E Y ρ g _ (fun _ _ hp => hp.keys)
  · rintro ⟨a,b⟩ hx
    cases a with
    | initial => rfl
    | replied k _ => exact (h k (hx.resolve_left (by simp [keyOf]))).1
    | finished k M u => exact congrFun (congrFun (h k (hx.resolve_left (by simp [keyOf]))).2.1 M) u
  · rintro ⟨a,b⟩ hx
    cases a with
    | initial => rfl
    | replied k _ => simp only [outbox,(h k (hx.resolve_left (by simp [keyOf]))).2.2.1]
    | finished k M u => simp only [outbox,(h k (hx.resolve_left (by simp [keyOf]))).2.2.2]

theorem switch_eq {j : Option S.First} {T : S.Table} {V V' : S.First → S.Table}
    {f f' : Strategy S}
    (h : ∀ k, some k = j → V k = V' k ∧ f.first k = f'.first k ∧ f.last k = f'.last k) :
    part sid E Y ρ g keyOf j (switch T V) f =
      part sid E Y ρ g keyOf j (switch T V') f' :=
  key_eq sid E Y ρ g fun k hk => ⟨(h k hk).1,by rw [(h k hk).1],(h k hk).2⟩

theorem constant (T : S.Table) : (fun _ : Log S => T) = switch T (fun _ => T) := by
  funext x
  rcases x with ⟨_|_|_,_⟩ <;> rfl

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
