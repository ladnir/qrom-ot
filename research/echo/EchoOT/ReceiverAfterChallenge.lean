module

public import EchoOT.ReceiverBeforeFlight
public import EchoOT.SenderBeforeChoice
import all EchoOT.ReceiverBeforeFlight
import all EchoOT.SenderBeforeChoice
import all EchoOT.Network
import all EchoOT.Execution
import all EchoOT.Real

/-! Table-independent routing after the sender posts the challenge. At most two
commands inspect a secret: delivery of the echo, and arrival of a late offer. -/
public section
namespace EchoOT.ReceiverAfterChallenge
open LocalUC

inductive Phase (M : Type) where
  | echo (offer : Option (Real.Branches M))
  | late
  | closed

structure State (K C M CC MC Proof : Type) where
  addresses : Real.Branches K
  phase : Phase M
  incoming : Array (Real.Branches K ⊕ C)
  outgoing : Array (SenderBeforeChoice.Packet CC MC Proof)
  nextSender : ℕ
  nextReceiver : ℕ
  aborted : Bool

variable {K : Type} {P : Real.Primitives K}
abbrev St (P : Real.Primitives K) :=
  State K P.Challenge P.Message P.ChallengeCipher P.MessageCipher P.Proof

inductive Event (C M : Type) where
  | echo (x : C) (offer : Option (Real.Branches M))
  | late (offer : Real.Branches M)

def phase (s : St P) : Real.SenderState P :=
  match s.phase with
  | .echo offer => .waitEcho s.addresses offer
  | .late => .waitOffer s.addresses
  | .closed => .closed

def native (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P) (s : St P) : Network.State P where
  receiverTape := ρ
  senderTape := σ
  sender := phase s
  fromSender := s.outgoing.map SenderBeforeChoice.unpack
  fromReceiver := s.incoming.map ReceiverBeforeFlight.unpack
  nextToSender := s.nextSender
  nextToReceiver := s.nextReceiver
  senderAborted := s.aborted

def cut (s : St P) : Execution.Command (Ideal.Input P.Message) (Network.Query P) →
    Option (Event P.Challenge P.Message)
  | .network .deliverToSender =>
    match s.phase, s.incoming[s.nextSender]? with
    | .echo offer, some (.inr x) => some (.echo x offer)
    | _, _ => none
  | .honestParty 0 (.offer a b) =>
    match s.phase with
    | .late => some (.late (fun i => Ideal.select a b i))
    | _ => none
  | _ => none

def party {C M CC MC Pr : Type} (i : Fin 2) (q : Ideal.Input M) (s : State K C M CC MC Pr) :
    Option (Ideal.Output M) × State K C M CC MC Pr :=
  match i.val, q, s.phase with
  | 0, .offer a b, .echo none => (none, {s with phase := .echo (some fun j => Ideal.select a b j)})
  | _,_,_ => (none,s)

def abort {C M CC MC Pr : Type} (s : State K C M CC MC Pr) : State K C M CC MC Pr := {s with outgoing := s.outgoing.push none, aborted := true, phase := .closed}

def wire (s : St P) : Network.Query P → Network.Reply P × St P
  | .readSender j => (.senderPacket (s.outgoing[j]?.map SenderBeforeChoice.unpack), s)
  | .readReceiver j => (.receiverPacket (s.incoming[j]?.map ReceiverBeforeFlight.unpack), s)
  | .deliverToReceiver =>
    if s.nextReceiver < s.outgoing.size then (.ok, {s with nextReceiver := s.nextReceiver+1})
    else (.unavailable,s)
  | .deliverToSender =>
    match s.incoming[s.nextSender]? with
    | none => (.unavailable,s)
    | some _ =>
      let t := {s with nextSender := s.nextSender+1}
      (.ok, match s.phase with | .closed => t | _ => abort t)
  | .injectSender _ => (.denied,s)
  | .injectReceiver x => (.ok, {s with incoming := s.incoming.push (ReceiverBeforeFlight.pack x)})

def route (s : St P) := Execution.route ({1} : Finset (Fin 2)) party (fun q t => wire (P := P) t q) s

variable [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge]
variable (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P)

private theorem party_eq (s : St P) (i : Fin 2) (q : Ideal.Input P.Message)
    (off : cut s (.honestParty i q) = none) :
    Network.partyStep {1} i q (native ρ σ s) =
      Prod.map id (native ρ σ) (party i q s) := by
  rcases s with ⟨addr,ph,l,r,ns,nr,ab⟩
  fin_cases i <;> cases q <;> cases ph with
  | echo m => cases m <;> rfl
  | late => first | rfl | simp [cut] at off
  | closed => rfl

private theorem wire_eq (s : St P) (q : Network.Query P)
    (off : cut s (.network q) = none) :
    Network.netStep {1} q (native ρ σ s) = Prod.map id (native ρ σ) (wire s q) := by
  cases q with
  | readSender | readReceiver => simp [Network.netStep,native,wire]
  | injectSender => rfl
  | injectReceiver pkt => simp [Network.netStep,native,wire,ReceiverBeforeFlight.unpack_pack]; rfl
  | deliverToReceiver =>
    by_cases has : s.nextReceiver < s.outgoing.size
    · simp [Network.netStep,Network.deliverToReceiver,native,wire,has]; rfl
    · simp [Network.netStep,Network.deliverToReceiver,native,wire,has]
  | deliverToSender =>
    rcases s with ⟨t,ph,l,r,ns,nr,ab⟩
    cases entry : l[ns]? with
    | none => simp [Network.netStep,Network.deliverToSender,native,wire,entry]
    | some pkt =>
      cases pkt <;> cases ph <;>
        simp [cut,entry] at off <;>
        simp [Network.netStep,Network.deliverToSender,Network.senderActivate,Real.senderStep,
          native,wire,phase,entry,abort,ReceiverBeforeFlight.unpack,SenderBeforeChoice.unpack]

theorem route_eq (s : St P) (q : Execution.Command (Ideal.Input P.Message) (Network.Query P))
    (off : cut s q = none) :
    Execution.real P {1} (native ρ σ s) q = Prod.map id (native ρ σ) (route s q) := by
  cases q with
  | network q =>
    simp only [Execution.real,Execution.route,route]
    rw [wire_eq ρ σ s q off]; cases wire s q; rfl
  | honestParty i x =>
    by_cases hi : i ∈ ({1} : Finset (Fin 2))
    · simp [Execution.real,Execution.route,route,hi]
    · simp only [Execution.real,Execution.route,route,hi,↓reduceIte]
      rw [party_eq ρ σ s i x off]; cases party i x s; rfl
  | corruptParty i x =>
    by_cases hi : i ∈ ({1} : Finset (Fin 2))
    · have index : i = 1 := by simpa using hi
      subst i
      simp only [Execution.real,Execution.route,route,hi,↓reduceIte]
      rw [party_eq ρ σ s 1 x (by cases x <;> rfl)]; cases party 1 x s; rfl
    · simp [Execution.real,Execution.route,route,hi]

end EchoOT.ReceiverAfterChallenge
