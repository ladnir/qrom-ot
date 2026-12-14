module

public import EchoOT.NativeReceiverFlight
public import EchoOT.NativeStage
import all EchoOT.NativeReceiverFlight
import all EchoOT.NativeReplay
import all EchoOT.NativeCutMap
import all EchoOT.ReceiverBeforeFlightNative

/-! Testing the entire native remainder on the residual of the measured
first flight. Normalization at the cut is unnecessary. -/
public section
namespace EchoOT.NativeReceiverFlight
open LocalUC NativeReplay NativeReplayScheduler NativeReplayActors NativeCutMap HonestSimulation
variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i) (G : O.Table i)
variable (ρ : Real.ReceiverTape ((I.routines i pub).bind G)) (σ : Real.SenderTape ((I.routines i pub).bind G))
variable {W : ℕ} {R : Type} [Fintype R]
  (fits : O.addressWidth i + O.answerWidth i ≤ W) (Z A : Controller O)
  (room : Room Z A i W) (s : Snapshot (Short I i pub))

def actualLeaf (b : Result (Short I i pub)) : Leaf O i (RealState I i pub G) :=
  leafMap (ReceiverBeforeFlight.native ((I.routines i pub).bind G) ρ σ) (b.restore G)

theorem evaluate (read : Leaf O i (RealState I i pub G) → World Z A (R := R) i → ℝ)
    (zero : ∀ b, read b 0 = 0) (v : World Z A (R := R) i) :
    (addressesPrefix (R := R) I i pub G Z A (cursorMap (ReceiverBeforeFlight.native ((I.routines i pub).bind G) ρ σ) (s.restore G))).score read v =
    (script (R := R) I i pub fits Z A room s).evaluate (NativeReplaySignature.sessionTable O i G)
      (fun b u => read (actualLeaf I i pub G ρ σ b)
        (NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory u))
      (environmentMemory fits Z A room.zMemory room.aMemory v) := by
  erw [ReceiverBeforeFlight.addressesPrefix_eq (R := R) I i pub G ρ σ Z A (s.restore G),score_map]
  apply Eq.symm
  apply run_evaluate (ReceiverBeforeFlight.endpoint I i pub) fits Z A _ room G rfl (halt I i pub) (s.rank+1) s
    (fun b u => read (actualLeaf I i pub G ρ σ b) (NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory u))
    (by intro b; rw [map_zero,zero])
  intro b u
  rw [NativeSenderChoiceState.recover_environmentMemory]
  rfl

end EchoOT.NativeReceiverFlight
