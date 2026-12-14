module

public import EchoOT.NativeSenderIdealWindow
public import EchoOT.NativeSenderTimingCost
import all EchoOT.PackedNativePrefix
import all EchoOT.NativeReplayScheduler
import all EchoOT.NativeSenderIdealWindow
import all EchoOT.NativeSenderReceiptNative
import all EchoOT.ProofInterface

/-! The hidden-address timing cost for the measured native handoff window. -/

public section

namespace EchoOT.NativeSenderIdealTiming

open Cslib.Quantum LocalUC NativeReplay NativeReplayActors NativeReplayScheduler HonestSimulation
open NativeReplayTimeline NativeReplayFlatten NativeReplaySharedActivation
open ProofInterface SenderProgramming
open scoped BigOperators

variable {K Q V Pad : ℕ → Type}
  [∀ j, Fintype (K j)] [∀ j, Nonempty (K j)] [∀ j, DecidableEq (K j)] [∀ j, AddCommGroup (K j)]
  [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
variable (D : ProofDomains.Family K Q V Pad) (i : ℕ) (I : Instance D.oracle) (pub : I.Public i)
variable {W : ℕ} {R : Type} [Fintype R]
variable (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z Adv : Controller D.oracle) (room : Room Z Adv i W)
variable (s : Snapshot (SenderBeforeChoice.Short I i pub)) (cap : ℕ)

abbrev WindowHistory := History (LocalUC.Bits W) (horizon (handoffStart I i pub s) cap)

noncomputable def handoffScript : Timeline fits (Ref W R) (Result Unit) :=
  let root := handoffStart I i pub s
  NativeReplayScheduler.run (handoffEndpoint I i pub) fits Z Adv (I.publicWord i {0} pub) room
    (fun h q => handoffRequest h.sideLeft q)
    (root.rank+1) root

omit [∀ j, DecidableEq (K j)] [∀ j, AddCommGroup (K j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] in
/-- A side that has physically halted cannot synchronize. All remaining
environment queries, including those following replies of `.inactive`,
remain inside the measured window until an environment terminal result. -/
theorem handoffScript_inactive (halted : s.sideLeft = 0) :
    (handoffScript (R := R) D i I pub fits Z Adv room s).every
      (fun | .pending _ _ => False | _ => True) := by
  let M := handoffEndpoint I i pub
  let stop (t : Snapshot Unit) (q : Request) := handoffRequest t.sideLeft q
  let done : Result Unit → Prop := fun | .pending _ _ => False | _ => True
  have off (fuel : ℕ) (t : Snapshot Unit) (empty : t.sideLeft = 0) :
      (NativeReplayScheduler.run (R := R) M fits Z Adv (I.publicWord i {0} pub) room stop fuel t).every done := by
    induction fuel generalizing t with
    | zero => trivial
    | succ fuel ih =>
      cases owner : t.next with
      | side =>
        simpa only [NativeReplayScheduler.run,owner,empty,↓reduceIte] using
          ih {t with next := .environment, mail := .inactive, sideLeft := 0} rfl
      | environment =>
        by_cases clock : t.envLeft = 0
        · simp [NativeReplayScheduler.run,owner,clock,Script.every,done]
        · simp only [NativeReplayScheduler.run,owner,clock,↓reduceIte]
          apply NativeReplaySharedActivation.every
          intro word
          let input := frame (I.publicWord i {0} pub) t.mail
          let act := EnvAction.decode (List.ofFn (word ∘ Fin.castLEEmb
            (NativeReplayFixedActivation.outputCap Z.circuit i (Z.read i input) (room.zActivation input))))
          change (route (R := R) M fits stop t (.environment act) _).every done
          have noStop : stop t (.environment act) = false := by
            cases act <;> simp [stop,empty,handoffRequest]
          rw [route, noStop]
          cases step : dispatch M t (.environment act) with
          | inl b => trivial
          | inr u =>
            have sideLe := (dispatch_clocks M rfl t u (.environment act) step).2
            exact ih u (Nat.le_zero.mp (empty ▸ sideLe))
  unfold handoffScript
  exact off _ _ halted

variable (physical : D.oracle.Address i) (logical : K i)
variable (v : World Z Adv (R := R) i) (unit : ‖v‖ = 1)

noncomputable def handoffPrefix :
    Prefix (K i) (Q i) (V i) (NativeSenderChoice.PrefixWork (R := R) D i fits)
      (WindowHistory D i I pub (W := W) s cap) (D i).answerWidth :=
  PackedNativePrefix.toPrefix D i (fun _ : Fin W => false) physical logical (horizon (handoffStart I i pub s) cap)
    (handoffScript (R := R) D i I pub fits Z Adv room s)
    (environmentMemory fits Z Adv room.zMemory room.aMemory v)
    ((environmentMemory_norm fits Z Adv room v).trans unit)

omit [∀ j, AddCommGroup (K j)] in
theorem handoffPrefix_queries :
    MeasuredQueries.queries (handoffPrefix D i I pub fits Z Adv room s cap physical logical v unit).schedule =
      horizon (handoffStart I i pub s) cap :=
  PackedNativePrefix.queries _ _ _ _ _ _ _ _ _

omit [∀ j, DecidableEq (K j)] [∀ j, AddCommGroup (K j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] in
theorem handoffScript_within
    (zCap : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ cap)
    (aCap : ∀ w, (CircuitPort.Description Adv.circuit i (Adv.read i w)).instructions.length ≤ cap) :
    (handoffScript (R := R) D i I pub fits Z Adv room s).within (horizon (handoffStart I i pub s) cap) :=
  NativeReplayScheduler.run_within (handoffEndpoint I i pub) fits Z Adv (I.publicWord i {0} pub) room
    _ _ _ cap zCap aCap

omit [∀ j, DecidableEq (K j)] [∀ j, AddCommGroup (K j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] in
theorem handoffBudget_le
    (z : s.envLeft ≤ Z.activations.eval i) (a : s.sideLeft ≤ Adv.activations.eval i) :
    horizon (handoffStart I i pub s) cap ≤ (2 * Z.activations.eval i + Adv.activations.eval i + 2) * (cap+4) := by
  unfold horizon Snapshot.rank handoffStart
  apply Nat.mul_le_mul_right
  change 2 * (s.envLeft - 1) + s.sideLeft + (if s.next = .side then 1 else 0) + 1 ≤ _
  have next : (if s.next = .side then 1 else 0) ≤ 1 := by split <;> omega
  omega

omit [∀ j, DecidableEq (K j)] [∀ j, AddCommGroup (K j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] in
set_option backward.isDefEq.respectTransparency false in
/-- The erased script evaluates the actual native execution up to handoff.
A pending leaf is reattached to its original queue and full joint state. -/
theorem handoffScript_native (G : D.oracle.Table i) (t : Real.Branches (I.K i))
    (read : Result Unit → Space fits (Ref W R) → ℝ) (zero : ∀ b, read b 0 = 0)
    (actual : Leaf D.oracle i (NativeSenderReceipt.Short I i pub) → World Z Adv (R := R) i → ℝ)
    (agree : ∀ b v, read b (environmentMemory fits Z Adv room.zMemory room.aMemory v) =
      actual (NativeCutMap.leafMap (fun _ : Unit => (NativeSenderReceipt.firstSnapshot I i pub s t).endpoint)
        (b.restore G)) v)
    (v : World Z Adv (R := R) i) :
    let first := NativeSenderReceipt.firstSnapshot I i pub s t
    (handoffScript (R := R) D i I pub fits Z Adv room s).evaluate
      (NativeReplaySignature.sessionTable D.oracle i G) read
      (environmentMemory fits Z Adv room.zMemory room.aMemory v) =
    (NativeReplay.run Z Adv (NativeSenderReceipt.endpoint I i pub) (I.publicWord i {0} pub)
      (fun c q => beforeHandoff i (cursorMap (fun _ => ()) c) q)
      ((handoffStart I i pub s).rank+1) (first.restore G)).score actual v := by
  let f : Unit → NativeSenderReceipt.Short I i pub := fun _ => (NativeSenderReceipt.firstSnapshot I i pub s t).endpoint
  let root := handoffStart I i pub s
  let T := NativeReplay.run (R := R) Z Adv (handoffEndpoint I i pub) (I.publicWord i {0} pub)
    (beforeHandoff i) (root.rank+1) (root.restore G)
  let nativeRead : Leaf D.oracle i Unit → World Z Adv (R := R) i → ℝ :=
    fun b => actual (NativeCutMap.leafMap f b)
  calc
    _ = T.score nativeRead v := by
      unfold handoffScript
      exact NativeReplayScheduler.run_evaluate (handoffEndpoint I i pub) fits Z Adv (I.publicWord i {0} pub)
        room G rfl (fun h q => handoffRequest h.sideLeft q) (root.rank+1) root read zero nativeRead agree v
    _ = (NativeCutMap.map (NativeCutMap.leafMap f) T).score actual v := (NativeCutMap.score_map _ _ _ _).symm
    _ = _ := congrArg (fun tree => tree.score actual v)
      (first_handoff_native I i pub Z Adv G s t (root.rank+1)).symm

section Bound

variable (H : D.oracle.Table i) (p₀ p₁ : K i)

@[expose] def twoWrites (a : K i × K i) : Tables (K i) (Q i) (V i) :=
  updated (D.tables i H) p₀ a.2 a.1 p₁

omit [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] in
theorem twoWrites_native (a : K i × K i) (distinct : a.1 ≠ a.2) :
    twoWrites D i H p₀ p₁ a =
      D.tables i (D.oracle.write i
        (D.oracle.write i H (D.mrAddress i a.1) ((D.mrAnswer i a.1).symm (p₁ - a.2)))
        (D.mrAddress i a.2) ((D.mrAnswer i a.2).symm (p₀ - a.1))) := by
  rw [SenderMachine.Native.write_tables,SenderMachine.Native.write_tables]
  simp [twoWrites,updated,distinct]

omit [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)] in
private theorem twoWrites_encode_other {width : ℕ} (mr : K i ↪ BitVec width) (proof : V i ↪ BitVec width)
    (a : K i × K i) (x : K i ⊕ Q i) (h₁ : x ≠ .inl a.1) (h₂ : x ≠ .inl a.2) :
    Tables.encode (twoWrites D i H p₀ p₁ a) mr proof x =
      Tables.encode (D.tables i H) mr proof x := by
  cases x with
  | inl k =>
    exact congrArg mr (updated_other (D.tables i H) p₀ a.2 a.1 p₁ k
      (fun h => h₂ (congrArg Sum.inl h)) (fun h => h₁ (congrArg Sum.inl h)))
  | inr q => simp [twoWrites,Tables.encode]

variable {U : Type} [Fintype U]
variable (post : (K i × K i) → WindowHistory D i I pub (W := W) s cap →
  Workspace (K i) (Q i) (NativeSenderChoice.PrefixWork (R := R) D i fits) (D i).answerWidth →ₗᵢ[ℂ]
    EuclideanSpace ℂ U)
variable (event : (K i × K i) → WindowHistory D i I pub (W := W) s cap → Finset U)

/-- This is the delay estimate on the native first-handoff window. The same
continuation receives the live residual and the programmed table at handoff.
The cap counts the full remaining controller horizon, including adaptive
environment activations before it ever yields. -/
theorem first_handoff_delay_bound :
    let pre := handoffPrefix D i I pub fits Z Adv room s cap physical logical v unit
    let run (G : K i × K i → Tables (K i) (Q i) (V i)) :=
      𝔼 a : K i, 𝔼 t : K i, ∑ m, Cslib.Quantum.measureProb
        (post (a,t) m (pre.branch (G (a,t)) m)) (event (a,t) m)
    |run (twoWrites D i H p₀ p₁) - run (fun _ => D.tables i H)| ≤
      2 * (horizon (handoffStart I i pub s) cap : ℝ) * Real.sqrt (2 / Fintype.card (K i)) := by
  let pre := handoffPrefix D i I pub fits Z Adv room s cap physical logical v unit
  let agree := twoWrites_encode_other D i H p₀ p₁ pre.mr pre.proof
  have gap := measured_delay_bound pre (D.tables i H) (twoWrites D i H p₀ p₁) agree post event
  have queries : MeasuredQueries.queries pre.schedule = horizon (handoffStart I i pub s) cap :=
    handoffPrefix_queries D i I pub fits Z Adv room s cap physical logical v unit
  rw [queries] at gap
  exact gap

/-- The online timing change also pays the exact uniform collision mass,
where an environment poll can distinguish the two early-abort policies. -/
theorem first_handoff_scheduled_bound (early late : K i → ℝ) (pointwise : ∀ a, |early a - late a| ≤ 1) :
    let pre := handoffPrefix D i I pub fits Z Adv room s cap physical logical v unit
    |scheduledScore pre post event (twoWrites D i H p₀ p₁) early -
      scheduledScore pre post event (fun _ => D.tables i H) late| ≤
      2 * (horizon (handoffStart I i pub s) cap : ℝ) * Real.sqrt (2 / Fintype.card (K i)) +
        (Fintype.card (K i) : ℝ)⁻¹ := by
  let pre := handoffPrefix D i I pub fits Z Adv room s cap physical logical v unit
  let agree := twoWrites_encode_other D i H p₀ p₁ pre.mr pre.proof
  have gap := scheduled_delay_bound pre (D.tables i H) (twoWrites D i H p₀ p₁) agree post event early late pointwise
  have queries : MeasuredQueries.queries pre.schedule = horizon (handoffStart I i pub s) cap :=
    handoffPrefix_queries D i I pub fits Z Adv room s cap physical logical v unit
  rw [queries] at gap
  exact gap

end Bound

end EchoOT.NativeSenderIdealTiming
