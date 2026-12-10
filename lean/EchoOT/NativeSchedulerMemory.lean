module

public import EchoOT.NativeSenderChoiceState
public import EchoOT.NativeReplayScheduler
import all EchoOT.NativeReplayTimeline
import all EchoOT.NativeReplay

/-! At every measured scheduler boundary, the entire subnormalized state is
in the canonical joint memory of the two controllers and the reference. -/
public section
namespace EchoOT.NativeReplayScheduler
open LocalUC NativeReplay NativeReplayActors NativeReplayTimeline NativeReplayFlatten NativeReplaySignature Finset
open scoped BigOperators
variable {O : Oracle} {i W : ℕ} {R T : Type} [Fintype R] (M : Endpoint O i T)
  (fits : O.addressWidth i + O.answerWidth i ≤ W) (Z A : Controller O) (pub : Word) (room : Room Z A i W)
  (stop : Snapshot T → Request → Bool) (fuel : ℕ) (s : Snapshot T)

theorem residual_memory (H : O.Table i) (readOnly : M.writes = none) (v : World Z A (R := R) i)
    (cap : ℕ) (covers : (run (R := R) M fits Z A pub room stop fuel s).within cap)
    (h : History (LocalUC.Bits W) cap) :
    let u := residual (Script.control (fun _ : Fin W => false)) (run M fits Z A pub room stop fuel s)
      (sessionTable O i H) (environmentMemory fits Z A room.zMemory room.aMemory v) h
    environmentMemory fits Z A room.zMemory room.aMemory
      (NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory u) = u := by
  let E := environmentMemory (R := R) fits Z A room.zMemory room.aMemory
  let V := NativeSenderChoiceState.recover (R := R) fits Z A room.zMemory room.aMemory
  let defect := fun u => ‖u - E (V u)‖ ^ 2
  let prog := run (R := R) M fits Z A pub room stop fuel s
  let idle := fun _ : Fin W => false
  let outcome := fun h : History (LocalUC.Bits W) cap => (state (Script.control idle) prog h).result
  let stateAt := fun h : History (LocalUC.Bits W) cap =>
    residual (Script.control idle) prog (sessionTable O i H) (E v) h
  have zero : defect 0 = 0 := by
    have eq : E 0 = 0 := norm_eq_zero.mp ((environmentMemory_norm fits Z A room (0 : World Z A (R := R) i)).trans norm_zero)
    simp [defect,eq,V]
  have all := run_evaluate M fits Z A pub room H readOnly stop fuel s (fun _ u => defect u)
    (fun _ => zero) (fun _ _ => 0)
    (fun _ u => by simp [defect,E,V,NativeSenderChoiceState.recover_environmentMemory]) v
  have none (tree : Tree (Joint Z A i R) (Leaf O i T)) (u : World Z A (R := R) i) :
      tree.score (fun _ _ => 0) u = 0 := by
    induction tree generalizing u with
    | leaf _ => rfl
    | observe _ _ _ ih => simp [Tree.score, ih]
  rw [none] at all
  rw [Script.schedule_evaluate idle _ prog cap covers (fun _ u => defect u) (fun _ => zero)] at all
  let term := fun j => ((outcome j).map (fun _ => defect (stateAt j))).getD 0
  have total : ∑ j, term j = 0 := all
  have pos (j) : 0 ≤ term j := by
    unfold term
    cases outcome j <;> simp [defect]
  have bound := (single_le_sum (fun (j : History (LocalUC.Bits W) cap) (_ : j ∈ univ) => pos j) (mem_univ h)).trans_eq total
  obtain ⟨b, hb⟩ := Script.result_some prog idle cap covers h
  change outcome h = some b at hb
  have vanish : defect (stateAt h) = 0 := le_antisymm (by simpa [term,hb] using bound) (sq_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [defect,pow_two] using vanish)))).symm

end EchoOT.NativeReplayScheduler
