module

public import EchoOT.NativeSenderChoiceState
public import EchoOT.PackedNativePrefix
public import EchoOT.SenderBeforeChoiceNative
import all EchoOT.NativeReplayScheduler
import all EchoOT.PackedNativePrefix
import all EchoOT.SenderBeforeChoiceNative
import all EchoOT.LocalUC
import all EchoOT.NativeReplayTimeline
import all EchoOT.NativeOracleSchedule
import all EchoOT.NativeReplaySignature

/-!
# The corrupt-sender prefix at the actual measured honest choice

The prefix keeps the corrupt sender's queued packets and abort notices.
The first honest choice is the pending measured command. Both raw oracle
domains are sampled after the fixed proof prefix has been selected.
-/

public section

namespace EchoOT.NativeSenderChoice

open Cslib.Quantum LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeReplayTimeline NativeReplayFlatten NativeReplaySharedActivation
open NativeReplaySignature Finset
open scoped BigOperators

variable {K Q V Pad : ℕ → Type}
  [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

variable (D : ProofDomains.Family K Q V Pad) (i : ℕ) (I : Instance D.oracle) (pub : I.Public i)
variable {W : ℕ} {R : Type} [Fintype R]
variable (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z A : Controller D.oracle) (room : Room Z A i W) (cap : ℕ)

abbrev Short := SenderBeforeChoice.Short I i pub

/-- The initial endpoint and both clocks are the actual native values. -/
@[expose] def start : Snapshot (Short D i I pub) :=
  { endpoint := {}
    envLeft := Z.activations.eval i
    sideLeft := A.activations.eval i }

def decode (q : Request) : Option Bool :=
  (NativeCutMap.decoded (SenderBeforeChoice.endpoint I i pub) q).bind
    (SenderBeforeChoice.cut (P := SenderBeforeChoice.Base I i pub))

def stop (_ : Snapshot (Short D i I pub)) (q : Request) : Bool := (decode D i I pub q).isSome

theorem stop_native (s : Cursor D.oracle i (Short D i I pub)) (q : Request) :
    stop D i I pub (Snapshot.capture s) q = SenderBeforeChoice.stop I i pub s q := by
  unfold stop decode SenderBeforeChoice.stop
  rfl

abbrev StartResult := Result (Short D i I pub)

noncomputable def script : Timeline fits (Ref W R) (StartResult D i I pub) :=
  NativeReplayScheduler.run (SenderBeforeChoice.endpoint I i pub) fits Z A
    (I.publicWord i {0} pub) room (stop D i I pub) ((start D i I pub Z A).rank+1) (start D i I pub Z A)

abbrev Budget := horizon (start D i I pub Z A) cap
abbrev Hist := History (LocalUC.Bits W) (Budget D i I pub Z A cap)

abbrev PrefixWork :=
  DomainQuery.Logical (D.oracle.Address i)
    (Work (D.oracle.Address i) (CommonWork D.oracle i fits (Ref W R)) (D i).answerWidth) (D i).answerWidth

noncomputable def observe (h : Hist (W := W) D i I pub Z A cap) :
    Option (StartResult D i I pub) :=
  (state (Script.control (fun _ : Fin W => false)) (script (R := R) D i I pub fits Z A room) h).result

noncomputable def choice (h : Hist (W := W) D i I pub Z A cap) : Option Bool :=
  (observe (R := R) D i I pub fits Z A room cap h).bind fun b =>
    match b with
    | .pending _ q => decode D i I pub q
    | _ => none

theorem observe_pending (h : Hist (W := W) D i I pub Z A cap)
    (s : Snapshot (Short D i I pub)) (q : Request)
    (issued : observe (R := R) D i I pub fits Z A room cap h = some (.pending s q)) :
    (decode D i I pub q).isSome ∧ s.envLeft ≤ Z.activations.eval i ∧ s.sideLeft ≤ A.activations.eval i :=
  Script.every_result (Result.valid (stop D i I pub) (start D i I pub Z A))
    (script (R := R) D i I pub fits Z A room) (fun _ : Fin W => false)
    (run_valid (R := R) (SenderBeforeChoice.endpoint I i pub) fits Z A (I.publicWord i {0} pub)
      room rfl (stop D i I pub) _ _) h (.pending s q) issued

theorem script_within
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ cap) :
    (script (R := R) D i I pub fits Z A room).within (Budget D i I pub Z A cap) :=
  NativeReplayScheduler.run_within (SenderBeforeChoice.endpoint I i pub) fits Z A
    (I.publicWord i {0} pub) room (stop D i I pub) _ (start D i I pub Z A) cap zCap aCap

theorem observe_some
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ cap)
    (h : Hist (W := W) D i I pub Z A cap) :
    ∃ b, observe (R := R) D i I pub fits Z A room cap h = some b :=
  Script.result_some (script (R := R) D i I pub fits Z A room) (fun _ : Fin W => false) _
    (script_within (R := R) D i I pub fits Z A room cap zCap aCap) h

variable (physical : D.oracle.Address i) (logical : K i)
variable [∀ i, DecidableEq (K i)] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]

noncomputable def measuredPrefix (v : World Z A (R := R) i) (unit : ‖v‖ = 1) :
    ProofInterface.Prefix (K i) (Q i) (V i) (PrefixWork (R := R) D i fits)
      (Hist (W := W) D i I pub Z A cap) (D i).answerWidth :=
  PackedNativePrefix.toPrefix D i (fun _ : Fin W => false) physical logical (Budget D i I pub Z A cap)
    (script (R := R) D i I pub fits Z A room) (environmentMemory fits Z A room.zMemory room.aMemory v)
    ((NativeReplayScheduler.environmentMemory_norm fits Z A room v).trans unit)

theorem prefix_queries (v : World Z A (R := R) i) (unit : ‖v‖ = 1) :
    MeasuredQueries.queries (measuredPrefix D i I pub fits Z A room cap physical logical v unit).schedule =
      Budget D i I pub Z A cap :=
  PackedNativePrefix.queries _ _ _ _ _ _ _ _ _

noncomputable def recover (u : Hybrid.Registers (K i ⊕ Q i) (D i).answerWidth
    (PrefixWork (R := R) D i fits)) : World Z A (R := R) i :=
  NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory
    (NativeSenderChoiceState.dropBus physical
      (NativeSenderChoiceState.dropBus (.inl logical : K i ⊕ Q i) u))

theorem recover_branch (v : World Z A (R := R) i) (unit : ‖v‖ = 1) (G : D.oracle.Table i)
    (h : Hist (W := W) D i I pub Z A cap) :
    recover (R := R) D i fits Z A room physical logical
      ((measuredPrefix D i I pub fits Z A room cap physical logical v unit).branch (D.tables i G) h) =
      NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory
        (NativeReplayFlatten.residual (Script.control (fun _ : Fin W => false))
          (script (R := R) D i I pub fits Z A room) (sessionTable D.oracle i G)
          (environmentMemory fits Z A room.zMemory room.aMemory v) h) := by
  unfold measuredPrefix PackedNativePrefix.toPrefix ProofInterface.Prefix.branch recover
  rw [NativeOracleSchedule.branch_domains, NativeSenderChoiceState.dropBus_attach]
  change NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory
    (NativeSenderChoiceState.dropBus physical (MeasuredQueries.branch
    (sessionTable D.oracle i G) _ _ h)) = _
  rw [Script.schedule, NativeReplayFlatten.flatten_branch_at, NativeSenderChoiceState.dropBus_attach]

section Support

variable (G : D.oracle.Table i) (v : World Z A (R := R) i)
variable (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
variable (aCap : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ cap)

include zCap aCap

omit [∀ j, DecidableEq (K j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] in
/-- Each terminal branch lies in the original joint-memory embedding.
The assertion follows by using squared distance from that embedding as
a nonnegative continuation readout of the exact scheduler. -/
theorem residual_canonical (h : Hist (W := W) D i I pub Z A cap) (b : StartResult D i I pub)
    (observed : observe (R := R) D i I pub fits Z A room cap h = some b) :
    let u := NativeReplayFlatten.residual (Script.control (fun _ : Fin W => false))
      (script (R := R) D i I pub fits Z A room) (sessionTable D.oracle i G)
      (environmentMemory fits Z A room.zMemory room.aMemory v) h
    environmentMemory fits Z A room.zMemory room.aMemory
      (NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory u) = u := by
  let M := SenderBeforeChoice.endpoint I i pub
  let t := start D i I pub Z A
  let E := environmentMemory (R := R) fits Z A room.zMemory room.aMemory
  let V := NativeSenderChoiceState.recover (R := R) fits Z A room.zMemory room.aMemory
  let defect := fun u => ‖u - E (V u)‖ ^ 2
  have defects : ∀ u, 0 ≤ defect u := by intro u; positivity
  have eZero : E 0 = 0 := by
    apply norm_eq_zero.mp
    exact (environmentMemory_norm fits Z A room (0 : World Z A (R := R) i)).trans norm_zero
  have zero : defect 0 = 0 := by simp [defect, eZero,V]
  have eq := NativeReplayScheduler.run_evaluate M fits Z A (I.publicWord i {0} pub) room G rfl
    (stop D i I pub) (t.rank+1) t (fun _ u => defect u) (fun _ => zero) (fun _ _ => 0)
    (fun b u => by simp [defect,E,V,NativeSenderChoiceState.recover_environmentMemory]) v
  have none (tree : Tree (Joint Z A i R) (Leaf D.oracle i (Short D i I pub))) (u : World Z A (R := R) i) :
      tree.score (fun _ _ => 0) u = 0 := by
    induction tree generalizing u with
    | leaf _ => rfl
    | observe _ _ _ ih => simp [Tree.score, ih]
  rw [none] at eq
  change (script (R := R) D i I pub fits Z A room).evaluate (sessionTable D.oracle i G)
    (fun _ u => defect u) (E v) = 0 at eq
  rw [Script.schedule_evaluate _ _ _ _ (script_within (R := R) D i I pub fits Z A room cap zCap aCap)
      (fun _ u => defect u) (fun _ => zero)] at eq
  let residual := fun j : Hist (W := W) D i I pub Z A cap =>
    NativeReplayFlatten.residual (Script.control (fun _ : Fin W => false))
      (script (R := R) D i I pub fits Z A room) (sessionTable D.oracle i G) (E v) j
  let term := fun j : Hist (W := W) D i I pub Z A cap =>
    ((observe (R := R) D i I pub fits Z A room cap j).map (fun _ => defect (residual j))).getD 0
  have total : ∑ j, term j = 0 := eq
  have nonneg (j : Hist (W := W) D i I pub Z A cap) : 0 ≤ term j := by
    unfold term
    cases observe (R := R) D i I pub fits Z A room cap j <;> simp [defects]
  have upper := (single_le_sum (fun j (_ : j ∈ univ) => nonneg j) (mem_univ h)).trans_eq total
  have selected : term h = defect (residual h) := by simp [term,observed]
  rw [selected] at upper
  have vanishes : defect (residual h) = 0 := le_antisymm upper (defects _)
  change ‖residual h - E (V (residual h))‖ ^ 2 = 0 at vanishes
  have hnorm : ‖residual h - E (V (residual h))‖ = 0 :=
    mul_self_eq_zero.mp (by simpa only [pow_two] using vanishes)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

noncomputable def liftedState (v : World Z A (R := R) i) :
    Hybrid.Registers (K i ⊕ Q i) (D i).answerWidth (PrefixWork (R := R) D i fits) :=
  DomainQuery.attach (.inl logical : K i ⊕ Q i) (DomainQuery.scale (D i).answerWidth)
    (DomainQuery.attach physical (DomainQuery.scale (D i).answerWidth)
      (environmentMemory fits Z A room.zMemory room.aMemory v))

theorem branch_lifted (unit : ‖v‖ = 1) (h : Hist (W := W) D i I pub Z A cap) (b : StartResult D i I pub)
    (observed : observe (R := R) D i I pub fits Z A room cap h = some b) :
    let u := (measuredPrefix D i I pub fits Z A room cap physical logical v unit).branch (D.tables i G) h
    u = liftedState D i fits Z A room physical logical (recover (R := R) D i fits Z A room physical logical u) := by
  dsimp only
  rw [recover_branch]
  unfold measuredPrefix PackedNativePrefix.toPrefix ProofInterface.Prefix.branch liftedState
  rw [NativeOracleSchedule.branch_domains]
  change DomainQuery.attach (.inl logical : K i ⊕ Q i) _ (MeasuredQueries.branch (sessionTable D.oracle i G)
    _ _ h) = _
  rw [Script.schedule, NativeReplayFlatten.flatten_branch_at,
    residual_canonical D i I pub fits Z A room cap G v zCap aCap h b observed]

end Support

variable (G : D.oracle.Table i)
variable (ρ : Real.ReceiverTape ((I.routines i pub).bind G)) (σ : Real.SenderTape ((I.routines i pub).bind G))

abbrev Actual := NativeReplay.RealState I i pub G

noncomputable def actualLeaf (b : StartResult D i I pub) : Leaf D.oracle i (Actual D i I pub G) :=
  NativeCutMap.leafMap (SenderBeforeChoice.native ((I.routines i pub).bind G) ρ σ) (b.restore G)

/-- Every real native leaf score factors through the stopped measured
prefix and the original joint workspace on that history. -/
theorem prefix_evaluate (v : World Z A (R := R) i) (unit : ‖v‖ = 1)
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ cap)
    (read : Leaf D.oracle i (Actual D i I pub G) → World Z A (R := R) i → ℝ)
    (zero : ∀ b, read b 0 = 0) :
    (choicePrefix (R := R) I i pub G Z A
      {endpoint := Network.initial (ρ,σ), table := G, envLeft := Z.activations.eval i,
        sideLeft := A.activations.eval i}).score read v =
      ∑ h : Hist (W := W) D i I pub Z A cap,
        ((observe (R := R) D i I pub fits Z A room cap h).map
          (fun b => read (actualLeaf D i I pub G ρ σ b)
            (recover (R := R) D i fits Z A room physical logical
              ((measuredPrefix D i I pub fits Z A room cap physical logical v unit).branch (D.tables i G) h)))).getD 0 := by
  let f := SenderBeforeChoice.native ((I.routines i pub).bind G) ρ σ
  let M := SenderBeforeChoice.endpoint I i pub
  let ori := start D i I pub Z A
  let s := ori.restore G
  have initial : HonestSimulation.cursorMap f s =
      ({endpoint := Network.initial (ρ,σ), table := G, envLeft := Z.activations.eval i,
        sideLeft := A.activations.eval i} : Cursor D.oracle i (Actual D i I pub G)) := by
    simp [f,s,ori,start,Snapshot.restore,HonestSimulation.cursorMap]
    exact SenderBeforeChoice.native_initial ρ σ
  rw [← initial, SenderBeforeChoice.choicePrefix_eq, NativeCutMap.score_map]
  let test := fun b u => read (actualLeaf D i I pub G ρ σ b)
    (NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory u)
  have correct := NativeReplayScheduler.run_evaluate M fits Z A (I.publicWord i {0} pub) room G rfl
    (stop D i I pub) (ori.rank+1) ori test (fun b => by
      unfold test
      rw [map_zero, zero])
    (fun b => read (NativeCutMap.leafMap f b))
    (fun b u => by
      unfold test
      rw [NativeSenderChoiceState.recover_environmentMemory]
      rfl) v
  change (NativeReplay.compile Z A M (I.publicWord i {0} pub) (SenderBeforeChoice.stop I i pub) s).score
    (fun b => read (NativeCutMap.leafMap f b)) v = _
  have thisRun : (NativeReplay.compile Z A M (I.publicWord i {0} pub)
      (SenderBeforeChoice.stop I i pub) s).score (fun b => read (NativeCutMap.leafMap f b)) v =
      (script (R := R) D i I pub fits Z A room).evaluate (sessionTable D.oracle i G) test
        (environmentMemory fits Z A room.zMemory room.aMemory v) := by
    change _ = (NativeReplayScheduler.run M fits Z A (I.publicWord i {0} pub) room
      (stop D i I pub) (ori.rank+1) ori).evaluate _ _ _
    rw [correct]
    unfold NativeReplay.compile
    rw [Snapshot.restore_rank]
    rfl
  rw [thisRun, Script.schedule_evaluate _ _ _ _ (script_within (R := R) D i I pub fits Z A room cap zCap aCap)
    test (fun b => by unfold test; rw [map_zero,zero])]
  apply sum_congr rfl
  intro h _
  simp only [recover_branch]
  rfl

end EchoOT.NativeSenderChoice
