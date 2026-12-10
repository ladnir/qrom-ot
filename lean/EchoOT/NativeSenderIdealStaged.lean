module

public import EchoOT.NativeSenderIdealCursor
public import EchoOT.NativeSenderExtractionIssued
import all EchoOT.NativeSenderIdealCursor
import all EchoOT.NativeSenderIdealReplay
import all EchoOT.NativeSenderReceiptStep
import all EchoOT.NativeSenderReceiptNative
import all EchoOT.NativeSenderReceiptMeasured
import all EchoOT.NativeSenderReceiptReadback
import all EchoOT.NativeSenderChoiceReadout
import all EchoOT.NativeReplayScheduler
import all EchoOT.NativeSenderReceipt
import all EchoOT.PackedInstance
import all EchoOT.SenderLWE
import all EchoOT.SenderProgramming
import all EchoOT.Network
import all EchoOT.Execution
import all EchoOT.LocalUC

/-! Identify the extracted verification and payload computations with the native logical role. -/

public section

namespace EchoOT.NativeSenderIdealReplay

open LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeReplayTimeline NativeReplaySharedActivation
open NativeReplaySignature (sessionTable)
open HonestSimulation PackedInstance SenderSoundness ProofInterface
open NativeSenderChoicePacked (Bound Instance)
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ i, DecidableEq (Q i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ) (A : p.Matrix i)

local notation "I" => Instance p B D ports
local notation "P" => primitives p B i A

variable (simTape : SenderMachine.Tape (primitives p B i A)) (G : D.oracle.Table i) (b : Bool)

section Keys

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] in
/-- The extracted verifier reads the same labelled keys installed by the two
physical writes. The identity is independent of the private choice. -/
theorem labelled_keys (H : Tables (p.Keys i) (Q i) (V i))
    (ρ : Real.Branches (Real.ReceiverTape P)) (different : (ρ false).opposite ≠ (ρ true).opposite) :
    let seeds := labelledSeeds p B i A ρ
    let tape := labelledTape p B i A ρ
    let ctx : Keys P (SenderLWE.labelledUpdate A H seeds).1 :=
      ⟨tape.addresses,b,tape.secret,by simpa [tape,labelledTape] using different⟩
    ctx.key = SenderMachine.keys P tape := by
  funext j
  dsimp only [Keys.key,labelledTape,SenderLWE.labelledUpdate]
  let seeds := labelledSeeds p B i A ρ
  have dt : (seeds false).2 ≠ (seeds true).2 := different
  cases j
  · change (seeds false).2 +
        (SenderProgramming.updated H (SenderLWE.normalKey A (seeds false).1)
          (seeds true).2 (seeds false).2 (SenderLWE.normalKey A (seeds true).1)).1 (seeds true).2 = _
    rw [SenderProgramming.updated_at_opposite _ _ _ _ _ dt, add_comm, sub_add_cancel]
    rfl
  · change (seeds true).2 +
        (SenderProgramming.updated H (SenderLWE.normalKey A (seeds false).1)
          (seeds true).2 (seeds false).2 (SenderLWE.normalKey A (seeds true).1)).1 (seeds false).2 = _
    rw [SenderProgramming.updated_at_chosen _ _ _ _ _ dt, add_comm, sub_add_cancel]
    rfl

end Keys

section Stable

variable (ρ : Real.ReceiverTape (Bound p B D ports i A G))
variable (σ : Real.SenderTape (Bound p B D ports i A G))
variable (selected : simTape.secret b = ρ.secret)

private theorem extractedRoute_before
    (s : NativeSenderReceipt.St P) (cmd : Cmd P) (h : NativeSenderReceipt.cut s cmd = none) :
    shadowRoute P simTape (B.proofSystem i A) (D.tables i G) b s cmd = NativeSenderReceipt.route s cmd := by
  cases cmd with
  | honestParty | corruptParty => rfl
  | network q =>
    cases q with
    | deliverToReceiver =>
      change NativeSenderReceipt.due s = none at h
      simp only [shadowRoute,Execution.route,extractedWire,h,NativeSenderReceipt.route]
    | _ => rfl

include selected in
set_option backward.isDefEq.respectTransparency false in
private theorem stable_route (s : NativeSenderReceipt.St P)
    (stable : s.phase = .payload ∨ s.phase = .closed) (cmd : Cmd P) :
    ((I).real i {0} A G).route (NativeSenderReceipt.native ρ σ b s) cmd =
      Prod.map id (NativeSenderReceipt.native ρ σ b)
        (shadowRoute P simTape (B.proofSystem i A) (D.tables i G) b s cmd) := by
  cases h : NativeSenderReceipt.cut s cmd with
  | none =>
    rw [extractedRoute_before p B D i A simTape G b s cmd h]
    exact NativeSenderReceipt.before_route I i A G ρ σ b s cmd h
  | some item =>
    have delivery : cmd = .network .deliverToReceiver := by
      cases cmd with
      | honestParty | corruptParty => cases h
      | network q => cases q <;> first | rfl | cases h
    subst cmd
    change NativeSenderReceipt.due s = some item at h
    have phase : s.phase = .payload := stable.resolve_right (by
      intro c
      simp [NativeSenderReceipt.due,c] at h)
    have queued : s.fromSender[s.nextToReceiver]? = some item := by
      simpa only [NativeSenderReceipt.due,phase] using h
    let R := (I).routines i A
    let P' := R.bind G
    let := (I).group i
    let := (I).eqKey i
    let := (I).eqChallenge i A
    change Prod.map (R.reply G) id
      (Prod.map Execution.Reply.network id (Network.netStep {0} .deliverToReceiver (NativeSenderReceipt.native ρ σ b s))) = _
    rw [NativeSenderReceipt.last_route ρ σ b s item phase queued,
      NativeSenderReceipt.lastStep_from_ideal ρ b s item simTape.secret selected]
    simp only [shadowRoute,Execution.route,extractedWire,h,receipt,phase,Prod.map]
    have eq :
        lastOutput P' simTape.secret b .extracted (@NativeSenderReceipt.classifyPayload _ P' item) =
        lastOutput P simTape.secret b .extracted (@NativeSenderReceipt.classifyPayload _ P item) := by
      rw [← lastOutput_eq,← lastOutput_eq]
      rcases item with _ | (_ | _) <;> rfl
    rw [eq]
    rfl

private theorem stable_step (s : NativeSenderReceipt.St P)
    (stable : s.phase = .payload ∨ s.phase = .closed) (cmd : Cmd P) :
    let t := (shadowRoute P simTape (B.proofSystem i A) (D.tables i G) b s cmd).2
    t.phase = .payload ∨ t.phase = .closed := by
  dsimp only
  cases h : NativeSenderReceipt.cut s cmd with
  | none =>
    rw [extractedRoute_before p B D i A simTape G b s cmd h,NativeSenderReceipt.route_phase]
    exact stable
  | some item =>
    have delivery : cmd = .network .deliverToReceiver := by
      cases cmd with
      | honestParty | corruptParty => cases h
      | network q => cases q <;> first | rfl | cases h
    subst cmd
    change NativeSenderReceipt.due s = some item at h
    have phase : s.phase = .payload := stable.resolve_right (by
      intro c
      simp [NativeSenderReceipt.due,c] at h)
    simp only [shadowRoute,Execution.route,extractedWire,h,receipt,phase,Prod.map,NativeSenderReceipt.closeStep]
    exact Or.inr rfl

include selected in
set_option backward.isDefEq.respectTransparency false in
/-- After confirmation, the staged honest receiver, the extracted cursor and
the ideal functionality have the same payload and poll suffix. This equality
allows arbitrary later environment and wrapped activations. -/
theorem stable_accept (Z Adv : Controller D.oracle) {R : Type} [Fintype R]
    (s : Snapshot (NativeSenderReceipt.St P))
    (stable : s.endpoint.phase = .payload ∨ s.endpoint.phase = .closed)
    (v : World Z Adv (R := R) i) :
    LocalUC.accept Z Adv (extractedEndpoint p B D ports i A simTape G b) ((I).publicWord i {0} A)
      (s.restore G) v =
    LocalUC.accept Z Adv ((I).real i {0} A G) ((I).publicWord i {0} A)
      (cursorMap (NativeSenderReceipt.native ρ σ b) (s.restore G)) v := by
  let Stable := {s : NativeSenderReceipt.St P // s.phase = .payload ∨ s.phase = .closed}
  let E := extractedEndpoint p B D ports i A simTape G b
  let route : Route (U := Stable) E := fun x q =>
    let t := shadowRoute P simTape (B.proofSystem i A) (D.tables i G) b x.val q
    (t.1,⟨t.2,stable_step p B D i A simTape G b x.val x.property q⟩)
  let u : Cursor D.oracle i Stable := cursorMap (fun _ => ⟨s.endpoint,stable⟩) (s.restore G)
  let f := fun x : Stable => NativeSenderReceipt.native ρ σ b x.val
  have h₁ : ∀ x q, E.route x.val q = Prod.map id Subtype.val (route x q) := fun _ _ => rfl
  have h₂ : ∀ x q, ((I).real i {0} A G).route (f x) q = Prod.map id f (route x q) :=
    fun x q => stable_route p B D ports i A simTape G b ρ σ selected x.val x.property q
  exact (accept_map E route Subtype.val h₁ Z Adv _ u v).trans
    (accept_map ((I).real i {0} A G) route f h₂ Z Adv _ u v).symm

end Stable

section Measured

open NativeSenderReceipt (program stopped pending observation)
open NativeSenderChoiceReadout (attach schedule)
open Cslib.Quantum

variable [∀ i, Fintype (Q i)]
variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z Adv : Controller D.oracle) (room : Room Z Adv i W)
variable (physical : D.oracle.Address i) (logical : p.Keys i) (budget : ℕ)

open NativeReplayFlatten

omit [∀ i, Fintype (Q i)] in
set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem measured_evaluate (s : Snapshot (NativeSenderReceipt.St P))
    (readAll : NativeReplayScheduler.Result (NativeSenderReceipt.St P) → Space fits (Ref W R) → ℝ)
    (zero : ∀ r, readAll r 0 = 0)
    (correct : ∀ r (u : World Z Adv (R := R) i),
      readAll r (environmentMemory fits Z Adv room.zMemory room.aMemory u) =
      NativeReplay.native Z Adv (extractedEndpoint p B D ports i A simTape G b)
        ((I).publicWord i {0} A) (r.restore G) u)
    (v : World Z Adv (R := R) i) :
    (program (R := R) D i fits Z Adv I A room s).evaluate (sessionTable D.oracle i G)
      readAll (environmentMemory fits Z Adv room.zMemory room.aMemory v) =
    LocalUC.accept Z Adv (extractedEndpoint p B D ports i A simTape G b)
      ((I).publicWord i {0} A) (s.restore G) v := by
  let E := extractedEndpoint p B D ports i A simTape G b
  let M := NativeSenderReceipt.endpoint I i A
  let pub := (I).publicWord i {0} A
  let read := NativeReplay.native (R := R) Z Adv E pub
  unfold program
  rw [NativeReplayScheduler.run_evaluate M fits Z Adv pub room G rfl (stopped I i A) _ s readAll zero read correct]
  let stop : Cursor D.oracle i (NativeSenderReceipt.St P) → NativeReplay.Request → Bool :=
    fun u q => stopped I i A (Snapshot.capture u) q
  let short := NativeReplay.run (R := R) Z Adv M pub stop (s.rank+1) (s.restore G)
  let later := NativeReplay.run (R := R) Z Adv E pub stop (s.rank+1) (s.restore G)
  have align : later = NativeCutMap.map (NativeCutMap.leafMap id) short := by
    have toShort : withRoute E NativeSenderReceipt.route = M := rfl
    have er := NativeCutMap.run_map (R := R) E NativeSenderReceipt.route id Z Adv pub stop stop
      (fun _ _ => rfl) (fun u q off cmd dec => by
        apply (extractedRoute_before p B D i A simTape G b u.endpoint cmd ?_).trans
          (by cases NativeSenderReceipt.route u.endpoint cmd; rfl)
        change ((NativeCutMap.decoded M q).bind (NativeSenderReceipt.cut u.endpoint)).isSome = false at off
        change NativeCutMap.decoded M q = some cmd at dec
        rw [dec] at off
        cases h : NativeSenderReceipt.cut u.endpoint cmd <;> simp_all)
      (s.rank+1) (s.restore G)
    rw [toShort] at er
    exact er
  have leaf_id (m : Leaf D.oracle i (NativeSenderReceipt.St P)) : NativeCutMap.leafMap id m = m := by
    cases m <;> rfl
  change short.score read v = _
  have score := NativeCutMap.score_map (NativeCutMap.leafMap id) short read v
  simp_rw [leaf_id] at score
  rw [← score,← align]
  exact NativeReplay.run_native Z Adv E pub stop _ _ v (Nat.lt_succ_self _)

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Splice history-dependent continuations at the extracted receiver's
confirmation cut, keeping the actual measured history and joint residual. -/
theorem measured_cut (s : Snapshot (NativeSenderReceipt.St P))
    (covers : (program (R := R) D i fits Z Adv I A room s).within budget)
    (k : History (LocalUC.Bits W) budget → AdaptiveProof.Tail (p.Keys i ⊕ Q i)
      (NativeSenderChoice.PrefixWork (R := R) D i fits) (D i).answerWidth)
    (eq : ∀ h r, observation D i fits budget (program (R := R) D i fits Z Adv I A room s) h = some r →
      ∀ u : World Z Adv (R := R) i,
      (k h).score (Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))
        (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory u)) =
      NativeReplay.native Z Adv (extractedEndpoint p B D ports i A simTape G b) ((I).publicWord i {0} A)
        (r.restore G) u)
    (v : World Z Adv (R := R) i) :
    let raw := program (R := R) D i fits Z Adv I A room s
    let E := extractedEndpoint p B D ports i A simTape G b
    (AdaptiveProof.Tail.observe (schedule D i fits physical logical budget raw) k).score
      (Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))
      (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory v)) =
    LocalUC.accept Z Adv E ((I).publicWord i {0} A) (s.restore G) v := by
  let E := extractedEndpoint p B D ports i A simTape G b
  let raw := program (R := R) D i fits Z Adv I A room s
  let pub := (I).publicWord i {0} A
  let tab := Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)
  let f := NativeSenderChoiceState.recover (R := R) fits Z Adv room.zMemory room.aMemory
  let read := NativeReplay.native (R := R) Z Adv E pub
  let readAll (r : NativeReplayScheduler.Result (NativeSenderReceipt.St P)) (w : Space fits (Ref W R)) :=
    read (r.restore G) (f w)
  have correct (r : NativeReplayScheduler.Result (NativeSenderReceipt.St P)) (u : World Z Adv (R := R) i) :
      readAll r (environmentMemory fits Z Adv room.zMemory room.aMemory u) = read (r.restore G) u := by
    unfold readAll f
    rw [NativeSenderChoiceState.recover_environmentMemory]
  have zero (r : NativeReplayScheduler.Result (NativeSenderReceipt.St P)) : readAll r 0 = 0 := by
    have origin : environmentMemory fits Z Adv room.zMemory room.aMemory
        (0 : World Z Adv (R := R) i) = 0 :=
      norm_eq_zero.mp (by rw [environmentMemory_norm fits Z Adv room,norm_zero])
    rw [← origin,correct]
    unfold read
    cases r with
    | exhausted => rfl
    | output bit => cases bit <;> simp [Result.restore,NativeReplay.native]
    | pending t q =>
      simp only [Result.restore,NativeReplay.native]
      cases e : q.route E (t.restore G) with
      | done bit => cases bit <;> simp
      | resume t' =>
        have bounds := accept_bounds Z Adv E pub t' (0 : World Z Adv (R := R) i)
        exact le_antisymm (by simpa using bounds.2) bounds.1
  have score := measured_evaluate p B D ports i A simTape G b fits Z Adv room s readAll zero correct v
  dsimp only
  rw [← score,Script.schedule_evaluate (fun _ : Fin W => false) _ raw budget covers readAll zero]
  conv_lhs => rw [AdaptiveProof.Tail.score]
  apply Finset.sum_congr rfl
  intro h _
  obtain ⟨r,seen⟩ := Script.result_some raw (fun _ : Fin W => false) budget covers h
  have observed : observation D i fits budget raw h = some r := seen
  have padded := NativeSenderReceipt.residual_canonical D i fits Z Adv I A room s budget G v covers h r observed
  let input := environmentMemory fits Z Adv room.zMemory room.aMemory v
  let u := residual (Script.control (fun _ : Fin W => false)) raw (sessionTable D.oracle i G) input h
  change (k h).score tab (MeasuredQueries.branch _ (attach D i fits physical logical input)
    (schedule D i fits physical logical budget raw) h) =
    ((observation D i fits budget raw h).map (fun x => readAll x u)).getD 0
  rw [observed]
  unfold NativeSenderChoiceReadout.schedule NativeSenderChoiceReadout.attach
  rw [NativeOracleSchedule.branch_domains,Script.schedule,flatten_branch_at]
  have table : NativeOracleSchedule.native D i G = sessionTable D.oracle i G := rfl
  rw [table]
  change (k h).score tab (attach D i fits physical logical u) = readAll r u
  have atWorld := eq h r observed (f u)
  change (k h).score tab (attach D i fits physical logical
    (environmentMemory fits Z Adv room.zMemory room.aMemory (f u))) = readAll r u at atWorld
  rw [show environmentMemory fits Z Adv room.zMemory room.aMemory (f u) = u from padded] at atWorld
  exact atWorld

end Measured

end EchoOT.NativeSenderIdealReplay
