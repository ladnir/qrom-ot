module

public import EchoOT.SenderBeforeChoice
public import EchoOT.ReceiverBeforeFlight
import all EchoOT.Network
import all EchoOT.Real
import all EchoOT.Execution
import all EchoOT.SenderBeforeChoice
import all EchoOT.ReceiverBeforeFlight

/-!
# The corrupt sender's delivery boundaries

The controller can read, append and schedule network packets. Between
receiver deliveries none of these operations needs the receiver's bit,
private tapes or oracle. The cut stops before consuming a queued item.
-/

public section

namespace EchoOT.NativeSenderReceipt

inductive Phase (K : Type) where
  | confirmation (addresses : Real.Branches K)
  | payload
  | closed

structure State (K C M CC MC Proof : Type) where
  phase : Phase K
  fromSender : Array (SenderBeforeChoice.Packet CC MC Proof)
  fromReceiver : Array (Real.Branches K ⊕ C)
  nextToSender : ℕ
  nextToReceiver : ℕ
  senderAborted : Bool
  output : Option (Ideal.Output M) := none

variable {K : Type} {P : Real.Primitives K}
abbrev St (P : Real.Primitives K) :=
  State K P.Challenge P.Message P.ChallengeCipher P.MessageCipher P.Proof
abbrev Item (P : Real.Primitives K) :=
  SenderBeforeChoice.Packet P.ChallengeCipher P.MessageCipher P.Proof

def receiver (b : Bool) : Phase K → Real.ReceiverState P
  | .confirmation addresses => .waitChallenge b addresses
  | .payload => .waitPayloads b
  | .closed => .closed

def native (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P) (b : Bool) (s : St P) :
    Network.State P where
  receiverTape := ρ
  senderTape := σ
  receiver := receiver b s.phase
  fromSender := s.fromSender.map SenderBeforeChoice.unpack
  fromReceiver := s.fromReceiver.map ReceiverBeforeFlight.unpack
  nextToSender := s.nextToSender
  nextToReceiver := s.nextToReceiver
  senderAborted := s.senderAborted
  output := s.output

def first (s : SenderBeforeChoice.St P) (t : Real.Branches K) : St P :=
  ⟨.confirmation t, s.outgoing, (#[]).push (.inl t), 0, 0, s.aborted, none⟩

def due {C M CC MC Proof : Type} (s : State K C M CC MC Proof) :
    Option (SenderBeforeChoice.Packet CC MC Proof) :=
  match s.phase with
  | .closed => none
  | .confirmation _ | .payload => s.fromSender[s.nextToReceiver]?

def cut (s : St P) : Execution.Command (Ideal.Input P.Message) (Network.Query P) → Option (Item P)
  | .network .deliverToReceiver => due s
  | _ => none

def party {C M CC MC Proof : Type} (i : Fin 2) (q : Ideal.Input M) (s : State K C M CC MC Proof) :
    Option (Ideal.Output M) × State K C M CC MC Proof :=
  if i = 0 then
    match q with
    | .abort =>
      (none, if s.senderAborted then s else {s with senderAborted := true, fromSender := s.fromSender.push none})
    | _ => (none,s)
  else
    match q with
    | .poll => (s.output, {s with output := none})
    | _ => (none,s)

def wire (s : St P) : Network.Query P → Network.Reply P × St P
  | .readSender j => (.senderPacket (s.fromSender[j]?.map SenderBeforeChoice.unpack),s)
  | .readReceiver j => (.receiverPacket (s.fromReceiver[j]?.map ReceiverBeforeFlight.unpack),s)
  | .deliverToSender =>
    if s.nextToSender < s.fromReceiver.size then (.ok, {s with nextToSender := s.nextToSender + 1})
    else (.unavailable,s)
  | .deliverToReceiver =>
    if s.nextToReceiver < s.fromSender.size then (.ok, {s with nextToReceiver := s.nextToReceiver + 1})
    else (.unavailable,s)
  | .injectReceiver _ => (.denied,s)
  | .injectSender p =>
    if s.senderAborted then (.unavailable,s)
    else (.ok,{s with fromSender := s.fromSender.push (SenderBeforeChoice.pack p)})

def route (s : St P) := Execution.route ({0} : Finset (Fin 2))
  (party (M := P.Message)) (fun q t => wire (P := P) t q) s

private theorem party_phase (s : St P) (j : Fin 2) (q : Ideal.Input P.Message) :
    (party j q s).2.phase = s.phase := by
  fin_cases j <;> cases q <;> cases h : s.senderAborted <;> simp [party,h]

private theorem wire_phase (s : St P) (q : Network.Query P) : (wire s q).2.phase = s.phase := by
  cases q <;> simp only [wire] <;> split <;> rfl

theorem route_phase (s : St P) (q : Execution.Command (Ideal.Input P.Message) (Network.Query P)) :
    (route s q).2.phase = s.phase := by
  cases q with
  | honestParty j x | corruptParty j x =>
    by_cases hj : j ∈ ({0} : Finset (Fin 2)) <;>
      simp [route, Execution.route, hj, party_phase, Prod.map]
  | network req => exact wire_phase s req

variable [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge]
variable (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P) (b : Bool)

private theorem party_agrees (s : St P) (i : Fin 2) (q : Ideal.Input P.Message) :
    Network.partyStep {0} i q (native ρ σ b s) = Prod.map id (native ρ σ b) (party i q s) := by
  fin_cases i <;> cases q <;> cases phase : s.phase <;>
    simp [Network.partyStep, Network.receiverActivate, Real.receiverStep, Network.corruptAbort,
      native, receiver, party, phase, Prod.map] <;>
    try (split <;> simp [phase, SenderBeforeChoice.unpack])

private theorem wire_agrees (s : St P) (q : Network.Query P) (before : cut s (.network q) = none) :
    Network.netStep {0} q (native ρ σ b s) = Prod.map id (native ρ σ b) (wire s q) := by
  cases q with
  | readSender j | readReceiver j => simp [Network.netStep,native,wire]
  | injectReceiver => rfl
  | injectSender p => cases h : s.senderAborted <;> simp [Network.netStep,wire,native,h,SenderBeforeChoice.unpack_pack]
  | deliverToSender =>
    by_cases h : s.nextToSender < s.fromReceiver.size <;>
      simp [Network.netStep,Network.deliverToSender,native,wire,h]
  | deliverToReceiver =>
    by_cases h : s.nextToReceiver < s.fromSender.size
    · cases phase : s.phase with
      | closed =>
        simp [Network.netStep,Network.deliverToReceiver,Network.receiverActivate,Real.receiverStep,
          native,receiver,wire,h,phase]
      | confirmation | payload => simp [cut,due,phase,Array.getElem?_eq_getElem h] at before
    · simp [Network.netStep,Network.deliverToReceiver,native,wire,h]

theorem route_agrees (s : St P) (q : Execution.Command (Ideal.Input P.Message) (Network.Query P))
    (before : cut s q = none) :
    Execution.real P {0} (native ρ σ b s) q = Prod.map id (native ρ σ b) (route s q) := by
  cases q with
  | network req =>
    simp only [Execution.real,Execution.route,route]
    rw [wire_agrees ρ σ b s req before]; cases wire s req; rfl
  | honestParty i x =>
    by_cases hi : i ∈ ({0} : Finset (Fin 2))
    · simp [Execution.real,Execution.route,route,hi]
    · simp only [Execution.real,Execution.route,route,hi,↓reduceIte]
      rw [party_agrees]; cases party i x s; rfl
  | corruptParty i x =>
    by_cases hi : i ∈ ({0} : Finset (Fin 2))
    · simp only [Execution.real,Execution.route,route,hi,↓reduceIte]
      rw [party_agrees]; cases party i x s; rfl
    · simp [Execution.real,Execution.route,route,hi]

end EchoOT.NativeSenderReceipt
