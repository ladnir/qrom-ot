module

public import EchoOT.NativeSenderReceiptTag
import all EchoOT.NativeSenderReceiptMeasured
import all EchoOT.NativeSenderReceiptStep
import all EchoOT.NativeSenderChoicePacked
import all EchoOT.PackedInstance
import all EchoOT.SenderSoundness
import all EchoOT.NativeReplayScheduler

/-! Native receipt, echo, payload and poll stages for a corrupt sender. -/

public section

namespace EchoOT.NativeSenderExtraction

open Cslib.Quantum LocalUC NativeReplay NativeReplayActors NativeReplayScheduler
open NativeSenderChoicePacked NativeSenderChoiceReadout NativeReplayTimeline
open NativeSenderReceipt SenderSoundness SenderSoundPrefix PackedInstance NativeReplaySharedActivation
open scoped BigOperators

attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ) (pub : p.Matrix i)
variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
variable (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)
variable (physical : D.oracle.Address i) (logical : p.Keys i)

abbrev PreHistory := NativeHistory p B D ports i pub (W := W) Z Adv cap
abbrev StageHistory := NativeSenderChoiceReadout.Hist W (suffixBudget D i Z Adv cap)
abbrev ReceiptHistory := StageHistory p D i (W := W) Z Adv cap × Real.Branches (p.Keys i)
abbrev PayloadHistory := StageHistory p D i (W := W) Z Adv cap × PackedRegev.Bits (p.challenge i)
abbrev AtCut := Result (Short (Instance p B D ports) i pub)
abbrev Cursor := Snapshot (Short (Instance p B D ports) i pub)
abbrev Tail := AdaptiveProof.Tail (p.Keys i ⊕ Q i)
  (NativeSenderChoice.PrefixWork (R := R) D i fits) (D i).answerWidth

def done (r : AtCut p B D ports i pub) : Tail (R := R) p D i fits :=
  .terminal (if r.accepted then Finset.univ else ∅)

noncomputable def confirmProgram (t : Real.Branches (p.Keys i)) (m : PreHistory p B D ports i pub (W := W) Z Adv cap) :
    Timeline fits (Ref W R) (AtCut p B D ports i pub) :=
  match NativeSenderChoice.observe (R := R) D i (Instance p B D ports) pub fits Z Adv room cap m with
  | some (.pending s _) =>
    program D i fits Z Adv (Instance p B D ports) pub room (firstSnapshot (Instance p B D ports) i pub s t)
  | some (.output bit) => .terminal (.output bit)
  | _ => .terminal .exhausted

noncomputable def confirmObservation (m : PreHistory p B D ports i pub (W := W) Z Adv cap)
    (h : ReceiptHistory p D i (W := W) Z Adv cap) : Option (AtCut p B D ports i pub) :=
  observation D i fits _ (confirmProgram (R := R) p B D ports i pub fits Z Adv room cap h.2 m) h.1

noncomputable def classifyReceipt (a : Option (AtCut p B D ports i pub)) : Receipt (primitives p B i pub) :=
  match a with
  | some (.pending s q) =>
    ((pending (Instance p B D ports) i pub s q).map classifyConfirmation).getD .withheld
  | _ => .withheld

noncomputable def receive (m : PreHistory p B D ports i pub (W := W) Z Adv cap)
    (h : ReceiptHistory p D i (W := W) Z Adv cap) : Receipt (primitives p B i pub) :=
  classifyReceipt p B D ports i pub (confirmObservation (R := R) p B D ports i pub fits Z Adv room cap m h)

noncomputable def payloadProgram (m : PreHistory p B D ports i pub (W := W) Z Adv cap)
    (h : ReceiptHistory p D i (W := W) Z Adv cap) (x : PackedRegev.Bits (p.challenge i)) :
    Timeline fits (Ref W R) (AtCut p B D ports i pub) :=
  match confirmObservation (R := R) p B D ports i pub fits Z Adv room cap m h with
  | some (.pending s _) =>
    let t := delivered (Instance p B D ports) i pub s (echoStep s.endpoint x)
    program D i fits Z Adv (Instance p B D ports) pub room t
  | some (.output bit) => .terminal (.output bit)
  | _ => .terminal .exhausted

noncomputable def lastObservation (m : PreHistory p B D ports i pub (W := W) Z Adv cap)
    (h : ReceiptHistory p D i (W := W) Z Adv cap) (l : PayloadHistory p D i (W := W) Z Adv cap) :
    Option (AtCut p B D ports i pub) :=
  observation D i fits _ (payloadProgram (R := R) p B D ports i pub fits Z Adv room cap m h l.2) l.1

noncomputable def classifyLast (a : Option (AtCut p B D ports i pub)) : PayloadFrame (primitives p B i pub) :=
  match a with
  | some (.pending s q) =>
    ((pending (Instance p B D ports) i pub s q).map classifyPayload).getD .withheld
  | _ => .withheld

noncomputable def closedProgram (s : Cursor p B D ports i pub) : Timeline fits (Ref W R) (AtCut p B D ports i pub) :=
  let I := Instance p B D ports
  NativeReplayScheduler.run (endpoint I i pub) fits Z Adv (I.publicWord i {0} pub) room
    (fun _ _ => false) (s.rank+1) s

noncomputable def finish (s : Cursor p B D ports i pub) : Tail (R := R) p D i fits :=
  let run := closedProgram (R := R) p B D ports i pub fits Z Adv room s
  .observe (schedule D i fits physical logical (suffixBudget D i Z Adv cap) run)
    (nextOrZero D i fits _ run (done (R := R) p B D ports i pub fits))

set_option backward.isDefEq.respectTransparency false in
theorem finish_exact (G : D.oracle.Table i)
    (ρ : Real.ReceiverTape (Bound p B D ports i pub G))
    (σ : Real.SenderTape (Bound p B D ports i pub G)) (b : Bool)
    (s : Cursor p B D ports i pub) (closed : s.endpoint.phase = .closed)
    (covers : (closedProgram (R := R) p B D ports i pub fits Z Adv room s).within (suffixBudget D i Z Adv cap))
    (v : World Z Adv (R := R) i) :
    (finish p B D ports i pub fits Z Adv room cap physical logical s).score
      (ProofInterface.Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i))
      (attach D i fits physical logical (environmentMemory fits Z Adv room.zMemory room.aMemory v)) =
      LocalUC.accept Z Adv ((Instance p B D ports).real i {0} pub G) ((Instance p B D ports).publicWord i {0} pub)
        (HonestSimulation.cursorMap (native ρ σ b) (s.restore G)) v := by
  let I := Instance p B D ports
  let tab := ProofInterface.Tables.encode (D.tables i G) (NativeOracleSchedule.mr D i) (NativeOracleSchedule.proof D i)
  unfold finish
  rw [observe_evaluate D i fits physical logical _ _ G covers]
  have eq (r : AtCut p B D ports i pub) (w : Space fits (Ref W R)) :
      (done (R := R) p B D ports i pub fits r).score tab (attach D i fits physical logical w) =
        if r.accepted then ‖w‖ ^ 2 else 0 := by
    by_cases h : r.accepted = true
    · simp [done, h, AdaptiveProof.Tail.score, measureProb_univ,
        NativeSenderChoiceReadout.attach, DomainQuery.norm_attach]
    · simp [done, h, AdaptiveProof.Tail.score, measureProb]
  have scoreEq : (fun r w => (done (R := R) p B D ports i pub fits r).score tab
      (attach D i fits physical logical w)) =
      (fun r w => if r.accepted then ‖w‖ ^ 2 else 0) := funext fun r => funext (eq r)
  rw [scoreEq]
  unfold closedProgram
  rw [NativeReplayScheduler.evaluate_accept (endpoint I i pub) fits Z Adv (I.publicWord i {0} pub) room G rfl]
  exact closed_accept I i pub G ρ σ b Z Adv s closed v

noncomputable def final (a : Option (AtCut p B D ports i pub))
    (output : Option (Ideal.Output (primitives p B i pub).Message)) : Tail (R := R) p D i fits :=
  match a with
  | some (.pending s _) =>
    finish (R := R) p B D ports i pub fits Z Adv room cap physical logical
      (delivered (Instance p B D ports) i pub s (closeStep s.endpoint output))
  | some (.output bit) => done (R := R) p B D ports i pub fits (.output bit)
  | _ => .terminal ∅

noncomputable def noEcho (m : PreHistory p B D ports i pub (W := W) Z Adv cap)
    (h : ReceiptHistory p D i (W := W) Z Adv cap) : NoEcho → Tail (R := R) p D i fits
  | .abort =>
    final p B D ports i pub fits Z Adv room cap physical logical
      (confirmObservation (R := R) p B D ports i pub fits Z Adv room cap m h) (some .aborted)
  | .withheld =>
    match confirmObservation (R := R) p B D ports i pub fits Z Adv room cap m h with
    | some (.output bit) => done (R := R) p B D ports i pub fits (.output bit)
    | _ => .terminal ∅

noncomputable def noFirst (m : PreHistory p B D ports i pub (W := W) Z Adv cap)
    (cause : NoEcho) : Tail (R := R) p D i fits :=
  match NativeSenderChoice.observe (R := R) D i (Instance p B D ports) pub fits Z Adv room cap m, cause with
  | some (.pending s _), .abort =>
    finish p B D ports i pub fits Z Adv room cap physical logical (collisionSnapshot (Instance p B D ports) i pub s)
  | some (.output bit), _ => done (R := R) p B D ports i pub fits (.output bit)
  | _, _ => .terminal ∅

noncomputable def confirmFamily (t : Real.Branches (p.Keys i)) :
    ScheduleFamily (p.Keys i) (Q i) (NativeSenderChoice.PrefixWork (R := R) D i fits)
      (PreHistory p B D ports i pub (W := W) Z Adv cap) (D i).answerWidth
      (ReceiptHistory p D i (W := W) Z Adv cap) :=
  .localStep (family D i fits physical logical
    (confirmProgram (R := R) p B D ports i pub fits Z Adv room cap t) (suffixBudget D i Z Adv cap))
    (fun _ _ => MeasuredFirstFlight.mark t)

noncomputable def replay : FlightReplay (primitives p B i pub) (Q i)
    (NativeSenderChoice.PrefixWork (R := R) D i fits)
    (PreHistory p B D ports i pub (W := W) Z Adv cap)
    (ReceiptHistory p D i (W := W) Z Adv cap) (PayloadHistory p D i (W := W) Z Adv cap) (D i).answerWidth where
  noFirst := noFirst (R := R) p B D ports i pub fits Z Adv room cap physical logical
  confirm m t := (confirmFamily (R := R) p B D ports i pub fits Z Adv room cap physical logical t).forHistory m
  receive := receive (R := R) p B D ports i pub fits Z Adv room cap
  replay m :=
    { noEcho := noEcho (R := R) p B D ports i pub fits Z Adv room cap physical logical m
      afterEcho := fun h x => tagged
        (schedule D i fits physical logical (suffixBudget D i Z Adv cap)
          (payloadProgram (R := R) p B D ports i pub fits Z Adv room cap m h x)) x
      last := fun h l => classifyLast p B D ports i pub
        (lastObservation (R := R) p B D ports i pub fits Z Adv room cap m h l)
      terminal := fun h l =>
        final (R := R) p B D ports i pub fits Z Adv room cap physical logical
          (lastObservation (R := R) p B D ports i pub fits Z Adv room cap m h l) }

end EchoOT.NativeSenderExtraction
