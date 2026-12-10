module

public import EchoOT.InteractiveSenderColdMeasured
import all EchoOT.NativeSenderChoice
import all EchoOT.NativeReplayScheduler
import all EchoOT.NativeReplaySharedActivation

/-! The measured honest choice belongs to the environment activation
before it enters the delayed first-handoff window. -/

public section
namespace EchoOT.InteractiveSender

open LocalUC PackedInstance NativeReplay NativeReplayActors NativeReplayScheduler NativeReplayTimeline
open NativeReplaySharedActivation
attribute [local instance] Parameters.prime

private def requestOwner : Request → Owner
  | .environment _ => .environment
  | .side _ => .side

private def resultOwner {T : Type} : Result T → Prop
  | .pending s q => s.next = requestOwner q
  | _ => True

private theorem run_owner {O : Oracle} {i W : ℕ} {T R : Type} [Fintype R]
    (M : Endpoint O i T) (fits : O.addressWidth i + O.answerWidth i ≤ W)
    (Z Adv : Controller O) (word : Word) (room : Room Z Adv i W)
    (stop : Snapshot T → Request → Bool) (fuel : ℕ) (s : Snapshot T) :
    (NativeReplayScheduler.run (R := R) M fits Z Adv word room stop fuel s).every resultOwner := by
  induction fuel generalizing s with
  | zero => trivial
  | succ fuel ih =>
    have routed (q : Request) (owner : s.next = requestOwner q) :
        (route (R := R) M fits stop s q (NativeReplayScheduler.run M fits Z Adv word room stop fuel)).every resultOwner := by
      unfold route
      split
      · exact owner
      · cases dispatch M s q with
        | inl b => trivial
        | inr t => exact ih t
    cases owner : s.next with
    | environment =>
      by_cases limit : s.envLeft = 0
      · simp [NativeReplayScheduler.run, owner, limit, Script.every, resultOwner]
      · simp only [NativeReplayScheduler.run, owner, limit, ↓reduceIte]
        exact NativeReplaySharedActivation.every _ _ _ _ _ _ (fun _ => routed _ owner)
    | side =>
      by_cases limit : s.sideLeft = 0
      · simp only [NativeReplayScheduler.run, owner, limit, ↓reduceIte]
        exact ih _
      · simp only [NativeReplayScheduler.run, owner, limit, ↓reduceIte, Script.every]
        exact NativeReplaySharedActivation.every _ _ _ _ _ _ (fun _ => routed _ owner)

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : Ports p B D) (i : ℕ) (A : p.Matrix i)
  {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
  (Z Adv : Controller D.oracle) (room : Room Z Adv i W) (cap : ℕ)

local notation "I" => instanceAt p B D ports

set_option backward.isDefEq.respectTransparency false in
theorem observed_choice_owner (m : NativeSenderChoice.Hist (W := W) D i I A Z Adv cap)
    (s : Snapshot (NativeSenderChoice.Short D i I A)) (q : Request)
    (issued : NativeSenderChoice.observe (R := R) D i I A fits Z Adv room cap m = some (.pending s q)) :
    s.next = .environment := by
  have owner := Script.every_result resultOwner
    (NativeSenderChoice.script (R := R) D i I A fits Z Adv room) (fun _ : Fin W => false)
    (run_owner (R := R) (SenderBeforeChoice.endpoint I i A) fits Z Adv ((I).publicWord i {0} A) room
      (NativeSenderChoice.stop D i I A) _ _) m (.pending s q) issued
  obtain ⟨b,chosen⟩ := Option.isSome_iff_exists.mp
    (NativeSenderChoice.observe_pending (R := R) D i I A fits Z Adv room cap m s q issued).1
  obtain ⟨w,rfl,_⟩ := decoded_choice p B D ports i A q b chosen
  exact owner

end EchoOT.InteractiveSender
