module

public import EchoOT.NativeSenderExtraction
public import EchoOT.NativeSenderExtractionSplice
import all EchoOT.NativeSenderExtraction
import all EchoOT.NativeSenderReceiptStep
import all EchoOT.SenderSoundness
import all EchoOT.PackedInstance
import all EchoOT.ProofDomains
import all EchoOT.LocalUC

/-! Exact native continuations at delivered confirmation and payload cuts. -/

public section

namespace EchoOT.NativeSenderExtraction

open LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeSenderChoicePacked NativeSenderChoiceReadout NativeSenderReceipt PackedInstance
open SenderSoundness ProofInterface HonestSimulation

attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ) (pub : p.Matrix i)
variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)
variable (physical : D.oracle.Address i) (logical : p.Keys i)
variable (G : D.oracle.Table i)
variable (ρ : Real.ReceiverTape (Bound p B D ports i pub G))
variable (σ : Real.SenderTape (Bound p B D ports i pub G)) (b : Bool)

set_option backward.isDefEq.respectTransparency false in
/-- Completing an actual pending payload uses the native poll continuation.
The output supplied to that continuation is from the ideal offer and release. -/
theorem final_payload (s : Cursor p B D ports i pub) (q : Request)
    (item : NativeSenderReceipt.Item (primitives p B i pub)) (phase : s.endpoint.phase = .payload)
    (queued : pending (Instance p B D ports) i pub s q = some item)
    (secrets : Real.Branches (primitives p B i pub).Secret) (selected : secrets b = ρ.secret)
    (v : World Z Adv (R := R) i)
    (covers : let output := lastOutput (primitives p B i pub) secrets b .extracted (classifyPayload item)
      (closedProgram (R := R) p B D ports i pub fits Z Adv room
        (delivered (Instance p B D ports) i pub s (closeStep s.endpoint output))).within (suffixBudget D i Z Adv cap)) :
    let I := Instance p B D ports
    let output := lastOutput (primitives p B i pub) secrets b .extracted (classifyPayload item)
    (final (R := R) p B D ports i pub fits Z Adv room cap physical logical (some (.pending s q)) output).score
      (Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))
      (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory v)) =
    NativeReplay.native Z Adv (I.real i {0} pub G) (I.publicWord i {0} pub)
      (.pending (cursorMap (native ρ σ b) (s.restore G)) q) v := by
  let I := Instance p B D ports
  let output := lastOutput (primitives p B i pub) secrets b .extracted (classifyPayload item)
  let next := delivered I i pub s (closeStep s.endpoint output)
  change (finish p B D ports i pub fits Z Adv room cap physical logical next).score _ _ = _
  rw [finish_exact p B D ports i pub fits Z Adv room cap physical logical G ρ σ b next rfl covers v]
  have deliveredNow := route_payload_extracted I i pub G ρ σ b s q item phase queued secrets selected
  simp only [NativeReplay.native]
  rw [deliveredNow]
  have outputEq : lastOutput ((I.routines i pub).bind G) secrets b .extracted
      (classifyPayload (P := (I.routines i pub).bind G) item) = output := by
    unfold output
    rw [← lastOutput_eq, ← lastOutput_eq]
    rcases item with _ | (_ | _) <;> rfl
  change LocalUC.accept Z Adv (I.real i {0} pub G) (I.publicWord i {0} pub)
      (cursorMap (native ρ σ b) (next.restore G)) v =
    LocalUC.accept Z Adv (I.real i {0} pub G) (I.publicWord i {0} pub)
      (cursorMap (native ρ σ b)
        ((delivered I i pub s (closeStep s.endpoint (lastOutput ((I.routines i pub).bind G)
          secrets b .extracted (classifyPayload (P := (I.routines i pub).bind G) item)))).restore G)) v
  rw [outputEq]

omit [∀ i, Fintype (Q i)] in
set_option backward.isDefEq.respectTransparency false in
/-- The actual receipt uses the packed scheme's authenticated statement and
returns the selected echo exactly when the native proof verifier accepts. -/
theorem confirm_delivered (s : Cursor p B D ports i pub) (q : Request)
    (ctx : Keys (primitives p B i pub) (D.tables i G).1)
    (c : Real.Branches (primitives p B i pub).ChallengeCipher) (π : Proof i)
    (phase : s.endpoint.phase = .confirmation ctx.addresses)
    (queued : pending (Instance p B D ports) i pub s q = some (some (.inl (c,π))))
    (choice : ctx.choice = b) (selected : ctx.secret b = ρ.secret) :
    let I := Instance p B D ports
    let t :=
      if verify (B.proofSystem i pub) (D.tables i G).2 ctx c π then
        echoStep s.endpoint (echo ctx c .selected)
      else abortStep s.endpoint
    q.route (I.real i {0} pub G) (cursorMap (native ρ σ b) (s.restore G)) =
      .resume (cursorMap (native ρ σ b) ((delivered I i pub s t).restore G)) := by
  let I := Instance p B D ports
  let P : Real.Primitives (p.Keys i) := Bound p B D ports i pub G
  have now := route_confirmation I i pub G ρ σ b s q ctx.addresses _ phase queued
  have verifyNow : P.verify ctx.addresses (Real.keys P ctx.addresses) c π =
      verify (B.proofSystem i pub) (D.tables i G).2 ctx c π :=
    packed_verification p B D ports i pub G ctx c π
  have check : confirmStep (P := P) ρ b s.endpoint ctx.addresses (some (.inl (c,π))) =
      if verify (B.proofSystem i pub) (D.tables i G).2 ctx c π then
        echoStep s.endpoint (echo ctx c .selected)
      else abortStep s.endpoint := by
    have x : P.decC ρ.secret (c b) = echo ctx c .selected := by
      have same := congrArg (fun sk => P.decC sk (c b)) selected
      refine same.symm.trans ?_
      simp only [echo,choice]
      rfl
    change (if P.verify ctx.addresses (Real.keys P ctx.addresses) c π then
      echoStep s.endpoint (P.decC ρ.secret (c b)) else abortStep s.endpoint) = _
    rw [verifyNow,x]
  exact now.trans (congrArg (fun t => LocalUC.Progress.resume
    (cursorMap (native ρ σ b) ((delivered I i pub s t).restore G))) check)

end EchoOT.NativeSenderExtraction
