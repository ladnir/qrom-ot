module

public import EchoOT.ReceiverAfterChallenge
public import EchoOT.ReceiverCut
import all EchoOT.ReceiverBeforeFlight
import all EchoOT.ReceiverAfterChallenge
import all EchoOT.SenderBeforeChoice
import all EchoOT.Real
import all EchoOT.Network
import all EchoOT.ReceiverCut
import all EchoOT.Execution

/-! Resuming the three cryptographic commands of the native corrupt-receiver game. -/
public section
namespace EchoOT.ReceiverAfterChallenge
open LocalUC

variable {K : Type} {P : Real.Primitives K}
variable (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P)

def begin (s : ReceiverBeforeFlight.St P) (r : ReceiverCut.Ready P)
    (ct : Real.Branches P.ChallengeCipher) (π : P.Proof) : St P where
  addresses := r.addresses
  phase := .echo r.offer
  incoming := s.incoming
  outgoing := #[some (.inl (ct,π))]
  nextSender := s.nextSender+1
  nextReceiver := s.nextReceiver
  aborted := false

theorem begin_eq (s : ReceiverBeforeFlight.St P) (r : ReceiverCut.Ready P)
    (waiting : s.phase = .waiting r.offer) (ct : Real.Branches P.ChallengeCipher) (π : P.Proof) :
    native ρ σ (begin s r ct π) =
      ReceiverCut.finish (ReceiverBeforeFlight.native P ρ σ s) r ct π := by
  simp [begin,native,phase,ReceiverCut.finish,ReceiverBeforeFlight.native,ReceiverBeforeFlight.notices,
    waiting,SenderBeforeChoice.unpack]

inductive Notice (MC : Type) where
  | abort
  | wait
  | send (ciphertexts : Real.Branches MC)

def install {C M CC MC Pr : Type} (s : State K C M CC MC Pr) : Notice MC → State K C M CC MC Pr
  | .abort => abort s
  | .wait => {s with phase := .late}
  | .send c => {s with phase := .closed, outgoing := s.outgoing.push (some (.inr c))}

variable [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge]

def afterEcho (t : Real.Branches K) (x : P.Challenge) (offer : Option (Real.Branches P.Message)) :
    Notice P.MessageCipher :=
  if x ≠ σ.challenge then .abort else match offer with
    | none => .wait
    | some m => .send (Real.messageCiphertexts P t σ m)

/-- The delivery is acknowledged and consumes one packet on all branches,
including a challenge mismatch and an echo that arrives before the offer. -/
theorem resume_echo (s : St P) (x : P.Challenge) (offer : Option (Real.Branches P.Message))
    (waiting : s.phase = .echo offer) (queued : s.incoming[s.nextSender]? = some (.inr x)) :
    Network.netStep {1} .deliverToSender (native ρ σ s) =
      (.ok,native ρ σ (install {s with nextSender := s.nextSender+1} (afterEcho σ s.addresses x offer))) := by
  by_cases eq : x = σ.challenge <;> cases offer <;>
    simp [Network.netStep,Network.deliverToSender,native,phase,queued,ReceiverBeforeFlight.unpack,
      Network.senderActivate,Real.senderStep,waiting,afterEcho,eq,install,abort,SenderBeforeChoice.unpack]

theorem resume_offer (s : St P) (a b : P.Message) (waiting : s.phase = .late) :
    Network.partyStep {1} 0 (.offer a b) (native ρ σ s) =
      (none,native ρ σ (install s (.send (Real.messageCiphertexts P s.addresses σ
        (fun j => Ideal.select a b j))))) := by
  simp [Network.partyStep,Network.senderActivate,native,phase,waiting,Real.senderStep,
    install,SenderBeforeChoice.unpack]

omit [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] in
theorem closed_no_cut (s : St P) (closed : s.phase = .closed)
    (q : Execution.Command (Ideal.Input P.Message) (Network.Query P)) : cut s q = none := by
  cases q with
  | honestParty j q => fin_cases j <;> cases q <;> simp [cut,closed]
  | corruptParty => rfl
  | network q => cases q <;> simp [cut,closed]

end EchoOT.ReceiverAfterChallenge
