module

public import EchoOT.NativeSenderReceiptMeasured
import all EchoOT.NativeSenderReceiptMeasured
import all EchoOT.NativeReplayScheduler

/-! Each receipt history retains the canonical native joint state. -/

public section

namespace EchoOT.NativeSenderReceipt

open Cslib.Quantum LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeReplayTimeline NativeReplayFlatten NativeReplaySignature NativeReplaySharedActivation
open Finset (sum_congr single_le_sum mem_univ univ)
open scoped BigOperators

variable {K Q V Pad : ℕ → Type}
  [∀ j, Fintype (K j)] [∀ j, Nonempty (K j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
variable (D : ProofDomains.Family K Q V Pad) (i : ℕ)
variable {W : ℕ} {R : Type} [Fintype R]
variable (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z A : Controller D.oracle) (I : Instance D.oracle) (pub : I.Public i) (room : Room Z A i W)
variable (s : Snapshot (Short I i pub)) (budget : ℕ)
variable (G : D.oracle.Table i) (v : World Z A (R := R) i)

theorem residual_canonical (covers : (program (R := R) D i fits Z A I pub room s).within budget)
    (h : History (LocalUC.Bits W) budget) (b : Result (Short I i pub))
    (seen : observation D i fits budget (program (R := R) D i fits Z A I pub room s) h = some b) :
    let u := residual (Script.control (fun _ : Fin W => false)) (program (R := R) D i fits Z A I pub room s)
      (sessionTable D.oracle i G) (environmentMemory fits Z A room.zMemory room.aMemory v) h
    environmentMemory fits Z A room.zMemory room.aMemory
      (NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory u) = u := by
  let M := endpoint I i pub
  let E := environmentMemory (R := R) fits Z A room.zMemory room.aMemory
  let V := NativeSenderChoiceState.recover (R := R) fits Z A room.zMemory room.aMemory
  let P := program (R := R) D i fits Z A I pub room s
  let defect := fun u => ‖u - E (V u)‖ ^ 2
  have defects : ∀ u, 0 ≤ defect u := by intro u; positivity
  have eZero : E 0 = 0 := norm_eq_zero.mp ((environmentMemory_norm fits Z A room
    (0 : World Z A (R := R) i)).trans norm_zero)
  have zero : defect 0 = 0 := by simp [defect,eZero,V]
  have eq := NativeReplayScheduler.run_evaluate M fits Z A (I.publicWord i {0} pub) room G rfl
    (stopped I i pub) (s.rank+1) s (fun _ u => defect u) (fun _ => zero) (fun _ _ => 0)
    (fun _ u => by simp [defect,E,V,NativeSenderChoiceState.recover_environmentMemory]) v
  have none (tree : Tree (Joint Z A i R) (Leaf D.oracle i (Short I i pub))) (u : World Z A (R := R) i) :
      tree.score (fun _ _ => 0) u = 0 := by
    induction tree generalizing u with
    | leaf _ => rfl
    | observe _ _ _ ih => simp [Tree.score,ih]
  rw [none] at eq
  change P.evaluate (sessionTable D.oracle i G) (fun _ u => defect u) (E v) = 0 at eq
  rw [Script.schedule_evaluate _ _ _ _ covers _ (fun _ => zero)] at eq
  let u := fun j : History (LocalUC.Bits W) budget =>
    residual (Script.control (fun _ : Fin W => false)) P (sessionTable D.oracle i G) (E v) j
  let term := fun j : History (LocalUC.Bits W) budget =>
    ((observation D i fits budget P j).map (fun _ => defect (u j))).getD 0
  have total : ∑ j, term j = 0 := eq
  have nonneg (j : History (LocalUC.Bits W) budget) : 0 ≤ term j := by
    unfold term
    cases observation D i fits budget P j <;> simp [defects]
  have upper := (single_le_sum (fun j (_ : j ∈ univ) => nonneg j) (mem_univ h)).trans_eq total
  have selected : term h = defect (u h) := by simp [term,P,seen]
  rw [selected] at upper
  have vanishes : defect (u h) = 0 := le_antisymm upper (defects _)
  change ‖u h - E (V (u h))‖ ^ 2 = 0 at vanishes
  have hnorm : ‖u h - E (V (u h))‖ = 0 :=
    mul_self_eq_zero.mp (by simpa only [pow_two] using vanishes)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

section Histories

open HonestSimulation ProofInterface
open NativeSenderChoiceReadout (attach schedule)

variable [∀ j, DecidableEq (K j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)]
variable (physical : D.oracle.Address i) (logical : K i)
variable (ρ : Real.ReceiverTape ((I.routines i pub).bind G))
variable (σ : Real.SenderTape ((I.routines i pub).bind G)) (b : Bool)

set_option backward.isDefEq.respectTransparency false in
/-- An arbitrary history-dependent continuation can be spliced at a measured
native receipt once its actual terminal cases agree on the retained state. -/
theorem histories_accept (covers : (program (R := R) D i fits Z A I pub room s).within budget)
    (k : History (LocalUC.Bits W) budget →
      AdaptiveProof.Tail (K i ⊕ Q i) (NativeSenderChoice.PrefixWork (R := R) D i fits) (D i).answerWidth)
    (agrees : ∀ h r, observation D i fits budget (program (R := R) D i fits Z A I pub room s) h = some r →
      ∀ ψ : World Z A (R := R) i,
      (k h).score (Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))
        (attach D i fits physical logical (environmentMemory fits Z A room.zMemory room.aMemory ψ)) =
      NativeReplay.native Z A (I.real i {0} pub G) (I.publicWord i {0} pub)
        (NativeCutMap.leafMap (native ρ σ b) (r.restore G)) ψ) :
    (AdaptiveProof.Tail.observe
      (schedule D i fits physical logical budget (program (R := R) D i fits Z A I pub room s)) k).score
      (Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))
      (attach D i fits physical logical (environmentMemory fits Z A room.zMemory room.aMemory v)) =
    LocalUC.accept Z A (I.real i {0} pub G) (I.publicWord i {0} pub)
      (cursorMap (native ρ σ b) (s.restore G)) v := by
  let M := endpoint I i pub
  let N := I.real i {0} pub G
  let pubWord := I.publicWord i {0} pub
  let P := program (R := R) D i fits Z A I pub room s
  let E := environmentMemory (R := R) fits Z A room.zMemory room.aMemory
  let V := NativeSenderChoiceState.recover (R := R) fits Z A room.zMemory room.aMemory
  let f : Short I i pub → Network.State ((I.routines i pub).bind G) := native ρ σ b
  let read := NativeReplay.native (R := R) Z A N pubWord
  let result (x : Result (Short I i pub)) (u : Space fits (Ref W R)) :=
    read (NativeCutMap.leafMap f (x.restore G)) (V u)
  have zero (x : Result (Short I i pub)) : result x 0 = 0 := by
    unfold result read
    rw [map_zero]
    cases x with
    | output bit => cases bit <;> simp [Result.restore,NativeCutMap.leafMap,NativeReplay.native]
    | exhausted => rfl
    | pending t q =>
      simp only [Result.restore,NativeCutMap.leafMap,NativeReplay.native]
      cases e : q.route N (cursorMap f (t.restore G)) with
      | done bit => cases bit <;> simp
      | resume t' =>
        have bounds := accept_bounds Z A N pubWord t' (0 : World Z A (R := R) i)
        have upper : accept Z A N pubWord t' (0 : World Z A (R := R) i) ≤ 0 := by simpa using bounds.2
        exact le_antisymm upper bounds.1
  have nativeScore : P.evaluate (sessionTable D.oracle i G) result (E v) =
      LocalUC.accept Z A N pubWord (cursorMap f (s.restore G)) v := by
    unfold P program
    rw [NativeReplayScheduler.run_evaluate M fits Z A pubWord room G rfl (stopped I i pub) _ s result zero
      (fun leaf => read (NativeCutMap.leafMap f leaf))
      (fun r u => by unfold result V; rw [NativeSenderChoiceState.recover_environmentMemory])]
    let T := NativeReplay.run (R := R) Z A M pubWord
      (fun u q => stopped I i pub (Snapshot.capture u) q) (s.rank+1) (s.restore G)
    change T.score (fun leaf => read (NativeCutMap.leafMap f leaf)) v = _
    calc
      _ = (NativeCutMap.map (NativeCutMap.leafMap f) T).score read v :=
        (NativeCutMap.score_map _ _ _ _).symm
      _ = (NativeReplay.run Z A N pubWord (nativeStop I i pub G) (s.rank+1)
          (cursorMap f (s.restore G))).score read v :=
        congrArg (fun tree => tree.score read v) (replay_at I i pub G ρ σ b Z A (s.rank+1) s).symm
      _ = _ := NativeReplay.run_native Z A N pubWord _ _ _ v (Nat.lt_succ_self _)
  rw [← nativeScore, Script.schedule_evaluate (fun _ : Fin W => false) _ P budget covers result zero]
  conv_lhs => rw [AdaptiveProof.Tail.score]
  apply sum_congr rfl
  intro h _
  obtain ⟨r,seen⟩ := Script.result_some P (fun _ : Fin W => false) budget covers h
  have observed : observation D i fits budget P h = some r := seen
  have canon := residual_canonical D i fits Z A I pub room s budget G v covers h r observed
  change (k h).score _ (MeasuredQueries.branch _
    (attach D i fits physical logical (E v)) (schedule D i fits physical logical budget P) h) =
    ((observation D i fits budget P h).map (fun b => result b (residual (Script.control (fun _ : Fin W => false))
      P (sessionTable D.oracle i G) (E v) h))).getD 0
  rw [observed]
  unfold NativeSenderChoiceReadout.schedule NativeSenderChoiceReadout.attach
  rw [NativeOracleSchedule.branch_domains, Script.schedule, flatten_branch_at]
  have table : NativeOracleSchedule.native D i G = sessionTable D.oracle i G := rfl
  rw [table]
  let actual := residual (Script.control (fun _ : Fin W => false)) P (sessionTable D.oracle i G) (E v) h
  change (k h).score _ (attach D i fits physical logical actual) = result r actual
  have atWorld := agrees h r observed (V actual)
  change (k h).score _ (attach D i fits physical logical (E (V actual))) = result r actual at atWorld
  change E (V actual) = actual at canon
  rw [canon] at atWorld
  exact atWorld

end Histories

end EchoOT.NativeSenderReceipt
