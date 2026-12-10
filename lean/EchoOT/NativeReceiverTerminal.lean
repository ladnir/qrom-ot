module

public import EchoOT.NativeReceiverPhases
import all EchoOT.NativeReplayScheduler
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeReceiverPostScore
import all EchoOT.NativeReceiverPhases
import all EchoOT.NativeReplay
import all EchoOT.NativeReplayTimeline

/-! The native environment's final decision after an abort or payload
publication includes arbitrarily scheduled post-terminal oracle queries. -/
public section
namespace EchoOT.NativeReceiverSegments
open LocalUC NativeReplay NativeReplayScheduler NativeReplayActors NativeCutMap ReceiverAfterChallenge
open NativeReplayTimeline
variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i) (H : O.Table i)
  (ρ : Real.ReceiverTape ((I.routines i pub).bind H)) (σ : Real.SenderTape ((I.routines i pub).bind H))
local notation "Shadow" => Short I i pub
variable {W : ℕ} {R : Type} [Fintype R] (fits : O.addressWidth i + O.answerWidth i ≤ W)
  (Z A : Controller O) (room : Room Z A i W) (fuel : ℕ)

private theorem score_congr {U V X B : Type} [Fintype U] [Fintype V] [Fintype X] {w : ℕ}
    (s : Script U V X w B) (P : B → Prop) (holds : s.every P) (g : U → BitVec w)
    (f f' : B → Hybrid.Registers U w V → ℝ) (same : ∀ b, P b → ∀ u, f b u = f' b u)
    (u : Hybrid.Registers U w V) : s.evaluate g f u = s.evaluate g f' u := by
  induction s generalizing u with
  | terminal b => exact same b holds _
  | localStep _ _ ih | oracle _ _ _ ih => exact ih holds _
  | observe _ _ ih => exact Finset.sum_congr rfl (fun x _ => ih x (holds x) _)

local notation "Phys" => NativeReplaySharedActivation.Space fits (Ref W R)
local notation "enc" => environmentMemory fits Z A room.zMemory room.aMemory
local notation "realTail" => tail I i pub H ρ σ Z A

/-- It suffices to compare continuations on genuine terminal events and
states in the native controller memory layout. -/
theorem run_score_with (s : Snapshot Shadow) (good : Result Shadow → Prop)
    (holds : (runFrom (R := R) I i pub fits Z A room fuel true s).every good)
    (enough : s.rank < fuel) (freq : Result Shadow → Phys → ℝ)
    (zero : ∀ b, freq b 0 = 0)
    (same : ∀ b, good b → ∀ v : World Z A (R := R) i, freq b (enc v) = realTail b v)
    (v : World Z A (R := R) i) :
    (runFrom (R := R) I i pub fits Z A room fuel true s).evaluate (NativeReplaySignature.sessionTable O i H)
      freq (enc v) = accept Z A (I.real i {1} pub H) (I.publicWord i {1} pub) (cursor I i pub H ρ σ s) v := by
  classical
  let protectedRead := fun b (u : Phys) => if good b then freq b u else
    realTail b (NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory u)
  have safeZero (b) : protectedRead b 0 = 0 := by
    by_cases ok : good b <;> simp [protectedRead,ok,zero,tail_zero]
  have agree (b) (v : World Z A (R := R) i) :
      protectedRead b (enc v) = realTail b v := by
    by_cases ok : good b
    · exact (ite_eq_left ok).trans (same b ok v)
    · simp [protectedRead,ok,NativeSenderChoiceState.recover_environmentMemory]
  let M := endpoint I i pub
  let observe := fun (b : Leaf O i Shadow) (w : World Z A (R := R) i) =>
    NativeReplay.native Z A (I.real i {1} pub H) (I.publicWord i {1} pub)
      (leafMap (ReceiverAfterChallenge.native ρ σ) b) w
  have first := run_evaluate M fits Z A (I.publicWord i {1} pub) room H rfl
    (fun s q => ((decoded M q).bind (cut s.endpoint)).isSome) fuel s protectedRead safeZero observe agree v
  have second := run_evaluate M fits Z A (I.publicWord i {1} pub) room H rfl
    (fun s q => ((decoded M q).bind (cut s.endpoint)).isSome) fuel s
    (fun b u => realTail b (NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory u))
    (fun b => by rw [map_zero,tail_zero]) observe
    (fun b u => by rw [NativeSenderChoiceState.recover_environmentMemory]; rfl) v
  calc
    _ = _ := score_congr _ _ holds _ freq protectedRead
      (fun _ ok _ => (ite_eq_left ok).symm) _
    _ = _ := first.trans second.symm
    _ = _ := run_score I i pub H ρ σ fits Z A room fuel s enough v

theorem run_score_of (s : Snapshot Shadow) (stage : Stage) (prior : allowed stage s.endpoint.phase)
    (enough : s.rank < fuel) (freq : Result Shadow → Phys → ℝ)
    (zero : ∀ b, freq b 0 = 0)
    (same : ∀ b, valid I i pub stage b → ∀ v : World Z A (R := R) i, freq b (enc v) = realTail b v)
    (v : World Z A (R := R) i) :
    (runFrom (R := R) I i pub fits Z A room fuel true s).evaluate (NativeReplaySignature.sessionTable O i H)
      freq (enc v) = accept Z A (I.real i {1} pub H) (I.publicWord i {1} pub) (cursor I i pub H ρ σ s) v :=
  run_score_with I i pub H ρ σ fits Z A room fuel s (valid I i pub stage)
    (run_phase (R := R) I i pub fits Z A room fuel stage s prior) enough freq zero same v

theorem terminal_score (s : Snapshot Shadow) (closed : s.endpoint.phase = .closed)
    (enough : s.rank < fuel) (v : World Z A (R := R) i) :
    (runFrom (R := R) I i pub fits Z A room fuel true s).evaluate (NativeReplaySignature.sessionTable O i H)
      (fun b u => if decision I i pub (some b) then ‖u‖ ^ 2 else 0) (enc v) =
      accept Z A (I.real i {1} pub H) (I.publicWord i {1} pub) (cursor I i pub H ρ σ s) v := by
  apply run_score_of I i pub H ρ σ fits Z A room fuel s .done (by rw [closed]; trivial) enough
    _ (by simp) _ v
  intro b ok u
  have term := done_terminal I i pub b ok
  cases b with
  | output b => cases b <;> simp [decision,tail,Result.restore,leafMap,NativeReplay.native,environmentMemory_norm fits Z A room]
  | exhausted => rfl
  | pending => contradiction

end EchoOT.NativeReceiverSegments
