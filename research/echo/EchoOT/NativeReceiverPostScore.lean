module

public import EchoOT.NativeReceiverResume
import all EchoOT.ReceiverAfterChallengeNative
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeReceiverResume
import all EchoOT.NativeReplay
import all EchoOT.NativeCutMap
import all EchoOT.NativeReplayScheduler
import all EchoOT.LocalUC

/-! At an echo or late offer, the actual scheduled comparison resumes on
the exact joint state produced by the two measured native controllers. -/
public section
namespace EchoOT.NativeReceiverSegments
open LocalUC NativeReplay NativeReplayScheduler NativeReplayActors NativeCutMap ReceiverAfterChallenge
variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i) (H : O.Table i)
  (ρ : Real.ReceiverTape ((I.routines i pub).bind H)) (σ : Real.SenderTape ((I.routines i pub).bind H))
local notation "Shadow" => Short I i pub
variable {W : ℕ} {R : Type} [Fintype R] (fits : O.addressWidth i + O.answerWidth i ≤ W)
  (Z A : Controller O) (room : Room Z A i W) (fuel : ℕ)

noncomputable def tail (b : Result Shadow) (v : World Z A (R := R) i) : ℝ :=
  NativeReplay.native Z A (I.real i {1} pub H) (I.publicWord i {1} pub)
    (leafMap (ReceiverAfterChallenge.native ρ σ) (b.restore H)) v

theorem tail_zero (b : Result Shadow) : tail (R := R) I i pub H ρ σ Z A b 0 = 0 := by
  cases b with
  | output b => cases b <;> simp [tail,leafMap,Result.restore,NativeReplay.native]
  | exhausted => rfl
  | pending s q =>
    unfold tail
    simp only [Result.restore,leafMap,NativeReplay.native]
    split
    · split <;> simp
    · apply le_antisymm _ (accept_bounds ..).1
      exact (accept_bounds ..).2.trans (by simp)

theorem tail_at (s : Snapshot Shadow) (q : Request) (e : Event (I.primitives i pub).Challenge (I.primitives i pub).Message)
    (issued : event I i pub (.pending s q) = some e) (v : World Z A (R := R) i) :
    tail I i pub H ρ σ Z A (.pending s q) v =
      accept Z A (I.real i {1} pub H) (I.publicWord i {1} pub)
        (cursor I i pub H ρ σ (applyNotice I i pub s q (actualNotice I i pub H σ s.endpoint e))) v := by
  have step := consume I i pub H ρ σ s q e issued
  simp only [tail,Result.restore,leafMap,NativeReplay.native]
  unfold cursor at step
  erw [step]
  rfl

theorem run_score (s : Snapshot Shadow) (enough : s.rank < fuel) (v : World Z A (R := R) i) :
    (runFrom (R := R) I i pub fits Z A room fuel true s).evaluate
        (NativeReplaySignature.sessionTable O i H)
        (fun b u => tail I i pub H ρ σ Z A b
          (NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory u))
        (environmentMemory fits Z A room.zMemory room.aMemory v) =
      accept Z A (I.real i {1} pub H) (I.publicWord i {1} pub) (cursor I i pub H ρ σ s) v := by
  let M := endpoint I i pub
  let ident := ReceiverAfterChallenge.native ρ σ
  let observed : Leaf O i Shadow → World Z A (R := R) i → ℝ := fun (b : Leaf O i Shadow) => NativeReplay.native Z A (I.real i {1} pub H) (I.publicWord i {1} pub) (leafMap ident b)
  have scripted := run_evaluate M fits Z A (I.publicWord i {1} pub) room H rfl
    (fun s q => ((decoded M q).bind (cut s.endpoint)).isSome) fuel s
    (fun b u => tail I i pub H ρ σ Z A b (NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory u))
    (fun b => by rw [map_zero,tail_zero]) observed
    (fun b u => by rw [NativeSenderChoiceState.recover_environmentMemory]; rfl) v
  have mapped := congrArg (fun tree => tree.score
    (NativeReplay.native Z A (I.real i {1} pub H) (I.publicWord i {1} pub)) v)
    (replay_at (R := R) I i pub H ρ σ Z A fuel (s.restore H))
  rw [score_map] at mapped
  calc
    _ = _ := scripted
    _ = _ := mapped.symm
    _ = _ := run_native Z A (I.real i {1} pub H) (I.publicWord i {1} pub) _ fuel _ v enough

end EchoOT.NativeReceiverSegments
