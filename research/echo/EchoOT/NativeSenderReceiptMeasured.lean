module

public import EchoOT.NativeSenderReceiptStep
import all EchoOT.NativeSenderReceiptNative
import all EchoOT.NativeSenderChoiceReadout
import all EchoOT.NativeReplayTimeline
import all EchoOT.NativeReplayScheduler
import all EchoOT.SenderSoundPrefix

/-! The receipt schedule keeps the native query instructions and residuals.
The padded schedule has one common slot shape for all first-flight histories. -/

public section

namespace EchoOT.NativeSenderReceipt

open Cslib.Quantum LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeReplayTimeline NativeReplayFlatten NativeReplaySignature
open Finset (sum_congr)
open NativeSenderChoiceReadout SenderSoundPrefix SenderSoundness NativeReplaySharedActivation
open ProofInterface
open scoped BigOperators

variable {K Q V Pad : ℕ → Type}
  [∀ j, Fintype (K j)] [∀ j, Nonempty (K j)] [∀ j, DecidableEq (K j)]
  [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
variable (D : ProofDomains.Family K Q V Pad) (i : ℕ)
variable {W : ℕ} {R : Type} [Fintype R]
variable (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z A : Controller D.oracle) (room : Room Z A i W)
variable (physical : D.oracle.Address i) (logical : K i) (budget : ℕ)
variable {B M : Type}

noncomputable def family (script : M → Timeline fits (Ref W R) B) :
    (steps : ℕ) → ScheduleFamily (K i) (Q i) (NativeSenderChoice.PrefixWork (R := R) D i fits)
      M (D i).answerWidth (History (LocalUC.Bits W) steps)
  | 0 => .start
  | n+1 => .slot (family script n)
    (fun m h =>
      let T := Script.control (fun _ : Fin W => false)
      let s := state T (script m) h
      (DomainQuery.route (.inl logical) (NativeOracleSchedule.address D i)).comp
        (DomainQuery.liftOp ((DomainQuery.route physical (T.address s)).comp (DomainQuery.liftOp (T.prepare s)))))
    (fun m h =>
      let T := Script.control (fun _ : Fin W => false)
      let s := state T (script m) h
      (DomainQuery.liftEmit ((DomainQuery.liftEmit (T.emit s)).comp
        (DomainQuery.finish physical (T.address s) (T.fixed s)))).comp
          (DomainQuery.finish (.inl logical) (NativeOracleSchedule.address D i) (fun _ => 0)))

set_option backward.isDefEq.respectTransparency false in
theorem family_schedule (script : M → Timeline fits (Ref W R) B) (m : M) :
    (family D i fits physical logical script budget).forHistory m =
      schedule D i fits physical logical budget (script m) := by
  induction budget with
  | zero => rfl
  | succ n ih =>
    simp only [family, ScheduleFamily.forHistory]
    unfold NativeSenderChoiceReadout.schedule Script.schedule
    rw [flatten]
    erw [DomainQuery.lower_slot]
    congr 1

theorem family_queries (script : M → Timeline fits (Ref W R) B) :
    (family D i fits physical logical script budget).queries = budget := by
  induction budget with
  | zero => rfl
  | succ n ih => simp only [family, ScheduleFamily.queries, ih]

variable (script : Timeline fits (Ref W R) B)

noncomputable def observation (h : History (LocalUC.Bits W) budget) : Option B :=
  (state (Script.control (fun _ : Fin W => false)) script h).result

noncomputable def nextOrZero (k : B → AdaptiveProof.Tail (K i ⊕ Q i)
      (NativeSenderChoice.PrefixWork (R := R) D i fits) (D i).answerWidth)
    (h : History (LocalUC.Bits W) budget) :=
  ((observation D i fits budget script h).map k).getD (.terminal ∅)

set_option backward.isDefEq.respectTransparency false in
theorem observe_evaluate (G : D.oracle.Table i) (covers : script.within budget)
    (k : B → AdaptiveProof.Tail (K i ⊕ Q i) (NativeSenderChoice.PrefixWork (R := R) D i fits) (D i).answerWidth)
    (v : Space fits (Ref W R)) :
    (AdaptiveProof.Tail.observe (schedule D i fits physical logical budget script)
      (nextOrZero D i fits budget script k)).score
      (Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))
      (attach D i fits physical logical v) =
      script.evaluate (sessionTable D.oracle i G)
        (fun b u => (k b).score
          (Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))
          (attach D i fits physical logical u)) v := by
  let tab := Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)
  have zero (b : B) : (k b).score tab (attach D i fits physical logical 0) = 0 := by
    have normZero : ‖attach (R := R) D i fits physical logical 0‖ = 0 := by
      unfold attach
      rw [DomainQuery.norm_attach,DomainQuery.norm_attach,norm_zero]
    have h := AdaptiveProof.Tail.score_bounds tab (k b) (attach D i fits physical logical 0)
    rw [normZero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact le_antisymm h.2 h.1
  rw [Script.schedule_evaluate (fun _ : Fin W => false) _ _ _ covers _ zero]
  conv_lhs => rw [AdaptiveProof.Tail.score]
  apply sum_congr rfl
  intro h _
  unfold NativeSenderChoiceReadout.schedule attach
  rw [NativeOracleSchedule.branch_domains, Script.schedule, flatten_branch_at]
  have table : NativeOracleSchedule.native D i G = sessionTable D.oracle i G := rfl
  rw [table]
  unfold nextOrZero observation
  cases (state (Script.control (fun _ : Fin W => false)) script h).result with
  | none => simp [AdaptiveProof.Tail.score,measureProb]
  | some b => simp only [Option.map_some, Option.getD_some]

open scoped Classical in
theorem evaluate_congr_on {Addr Memory Label Value : Type} {w : ℕ}
    [Fintype Addr] [Fintype Memory] [Fintype Label]
    (H : Addr → BitVec w) (s : Script Addr Memory Label w Value) (good : Value → Prop)
    (valid : s.every good) (f g : Value → Hybrid.Registers Addr w Memory → ℝ)
    (hg : ∀ b, good b → f b = g b) (u : Hybrid.Registers Addr w Memory) :
    s.evaluate H f u = s.evaluate H g u := by
  induction s generalizing u with
  | terminal b => exact congrFun (hg b valid) u
  | localStep op next ih | oracle a h next ih => apply ih valid
  | observe emit next ih =>
    simp only [Script.evaluate]
    exact sum_congr rfl fun b _ => ih b (valid b) _

section Cursor

variable (I : Instance D.oracle) (pub : I.Public i)
variable (fitRoom : Room Z A i W)

noncomputable def program (s : Snapshot (Short I i pub)) : Timeline fits (Ref W R) (Result (Short I i pub)) :=
  NativeReplayScheduler.run (endpoint I i pub) fits Z A (I.publicWord i {0} pub) fitRoom
    (stopped I i pub) (s.rank+1) s

omit [∀ j, DecidableEq (K j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] in
theorem program_within (s : Snapshot (Short I i pub)) (cap : ℕ)
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ cap)
    (horizonCap : horizon s cap ≤ budget) :
    (program (R := R) D i fits Z A I pub fitRoom s).within budget :=
  Script.within_mono _ (NativeReplayScheduler.run_within (endpoint I i pub) fits Z A
    (I.publicWord i {0} pub) fitRoom (stopped I i pub) (s.rank+1) s cap zCap aCap) horizonCap

open HonestSimulation in
set_option backward.isDefEq.respectTransparency false in
/-- Only reachable receipt leaves need a continuation agreement. -/
theorem staged_accept_on (G : D.oracle.Table i)
    (ρ : Real.ReceiverTape ((I.routines i pub).bind G))
    (σ : Real.SenderTape ((I.routines i pub).bind G)) (b : Bool)
    (s : Snapshot (Short I i pub))
    (covers : (program (R := R) D i fits Z A I pub fitRoom s).within budget)
    (good : Result (Short I i pub) → Prop) (valid : (program (R := R) D i fits Z A I pub fitRoom s).every good)
    (k : Result (Short I i pub) → AdaptiveProof.Tail (K i ⊕ Q i)
      (NativeSenderChoice.PrefixWork (R := R) D i fits) (D i).answerWidth)
    (agree : ∀ leaf, good leaf → ∀ v : World Z A (R := R) i,
      (k leaf).score (Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))
          (attach D i fits physical logical (environmentMemory fits Z A fitRoom.zMemory fitRoom.aMemory v)) =
        NativeReplay.native Z A (I.real i {0} pub G) (I.publicWord i {0} pub)
          (NativeCutMap.leafMap (native ρ σ b) (leaf.restore G)) v)
    (v : World Z A (R := R) i) :
    (AdaptiveProof.Tail.observe
      (schedule D i fits physical logical budget (program (R := R) D i fits Z A I pub fitRoom s))
      (nextOrZero D i fits budget (program (R := R) D i fits Z A I pub fitRoom s) k)).score
      (Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))
      (attach D i fits physical logical (environmentMemory fits Z A fitRoom.zMemory fitRoom.aMemory v)) =
      LocalUC.accept Z A (I.real i {0} pub G) (I.publicWord i {0} pub)
        (cursorMap (native ρ σ b) (s.restore G)) v := by
  classical
  let tab := Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)
  let read (leaf : Leaf D.oracle i (Short I i pub)) :=
    NativeReplay.native (R := R) Z A (I.real i {0} pub G) (I.publicWord i {0} pub)
      (NativeCutMap.leafMap (native ρ σ b) leaf)
  let readback := NativeSenderChoiceState.recover (R := R) fits Z A fitRoom.zMemory fitRoom.aMemory
  let allRead (leaf : Result (Short I i pub)) (u : Space fits (Ref W R)) :=
    if good leaf then (k leaf).score tab (attach D i fits physical logical u)
    else read (leaf.restore G) (readback u)
  rw [observe_evaluate D i fits physical logical budget _ G covers]
  refine (evaluate_congr_on (sessionTable D.oracle i G) _ good valid _ allRead
    (fun leaf ok => funext fun _ => (ite_eq_left ok).symm) _).trans ?_
  have correct (leaf : Result (Short I i pub)) (u : World Z A (R := R) i) :
      allRead leaf (environmentMemory fits Z A fitRoom.zMemory fitRoom.aMemory u) = read (leaf.restore G) u := by
    unfold allRead readback
    rw [NativeSenderChoiceState.recover_environmentMemory]
    by_cases h : good leaf
    · exact (ite_eq_left h).trans (agree leaf h u)
    · exact ite_eq_right h
  have zero (leaf : Result (Short I i pub)) : allRead leaf 0 = 0 := by
    have origin : environmentMemory fits Z A fitRoom.zMemory fitRoom.aMemory
        (0 : World Z A (R := R) i) = 0 :=
      norm_eq_zero.mp (by rw [environmentMemory_norm fits Z A fitRoom,norm_zero])
    rw [← origin, correct]
    unfold read NativeCutMap.leafMap
    cases leaf with
    | output bit => cases bit <;> simp [NativeReplay.native,Result.restore]
    | exhausted => rfl
    | pending u q =>
      simp only [Result.restore,NativeReplay.native]
      cases h : q.route (I.real i {0} pub G) (cursorMap (native ρ σ b) (u.restore G)) with
      | done bit => cases bit <;> simp
      | resume t =>
        have bounds := accept_bounds Z A (I.real i {0} pub G) (I.publicWord i {0} pub) t (0 : World Z A (R := R) i)
        have upper : accept Z A (I.real i {0} pub G) (I.publicWord i {0} pub) t
            (0 : World Z A (R := R) i) ≤ 0 := by simpa using bounds.2
        exact le_antisymm upper bounds.1
  unfold program
  rw [NativeReplayScheduler.run_evaluate (endpoint I i pub) fits Z A (I.publicWord i {0} pub)
    fitRoom G rfl (stopped I i pub) _ s allRead zero read correct]
  let f : Short I i pub → Network.State ((I.routines i pub).bind G) := native ρ σ b
  let initial := cursorMap f (s.restore G)
  let short := NativeReplay.run (R := R) Z A (endpoint I i pub) (I.publicWord i {0} pub)
    (fun u q => stopped I i pub (Snapshot.capture u) q) (s.rank+1) (s.restore G)
  let nativeRead := NativeReplay.native (R := R) Z A (I.real i {0} pub G) (I.publicWord i {0} pub)
  change short.score (fun leaf => nativeRead (NativeCutMap.leafMap f leaf)) v = _
  calc
    _ = (NativeCutMap.map (NativeCutMap.leafMap f) short).score nativeRead v :=
      (NativeCutMap.score_map _ _ _ _).symm
    _ = (NativeReplay.run Z A (I.real i {0} pub G) (I.publicWord i {0} pub)
        (nativeStop I i pub G) (s.rank+1) initial).score nativeRead v :=
      congrArg (fun tree => tree.score nativeRead v) (replay_at I i pub G ρ σ b Z A (s.rank+1) s).symm
    _ = _ := NativeReplay.run_native Z A (I.real i {0} pub G) _ _ _ _ v (Nat.lt_succ_self _)

end Cursor

end EchoOT.NativeSenderReceipt
