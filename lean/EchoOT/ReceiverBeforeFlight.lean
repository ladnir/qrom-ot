module

public import EchoOT.NativeReplayCuts
import all EchoOT.Network
import all EchoOT.Real
import all EchoOT.Execution

/-!
# The corrupt-receiver prefix before the first delivered address packet

Before the cut, the honest sender can store a private offer or reject a malformed
packet. The prefix below uses no key, randomness, prover, ciphertext operation or
oracle lookup. Its two logs also cover a receiver that withholds forever.
-/
public section
namespace EchoOT.ReceiverBeforeFlight
open LocalUC

inductive Phase (M : Type) where
  | waiting (offer : Option (Real.Branches M))
  | closed

structure State (K C M : Type) where
  phase : Phase M := .waiting none
  incoming : Array (Real.Branches K ⊕ C) := #[]
  nextSender : ℕ := 0
  nextReceiver : ℕ := 0

variable {K : Type} {P : Real.Primitives K}
abbrev St (P : Real.Primitives K) := State K P.Challenge P.Message

def pack : Real.FromReceiver P → Real.Branches K ⊕ P.Challenge
  | .addresses t => .inl t
  | .echo c => .inr c

def unpack : Real.Branches K ⊕ P.Challenge → Real.FromReceiver P
  | .inl t => .addresses t
  | .inr c => .echo c

theorem unpack_pack (packet : Real.FromReceiver P) : unpack (pack packet) = packet := by cases packet <;> rfl

def notices (P : Real.Primitives K) (s : St P) : Array (Network.SenderWire P) :=
  match s.phase with | .closed => #[.abort] | .waiting _ => #[]

def native (P : Real.Primitives K) (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P) (s : St P) :
    Network.State P where
  receiverTape := ρ
  senderTape := σ
  sender := match s.phase with | .waiting m => .waitAddresses m | .closed => .closed
  fromReceiver := s.incoming.map unpack
  fromSender := notices P s
  nextToSender := s.nextSender
  nextToReceiver := s.nextReceiver
  senderAborted := match s.phase with | .waiting _ => false | .closed => true

theorem native_initial (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P) :
    native P ρ σ {} = Network.initial (ρ,σ) := by simp [native,Network.initial,notices]

def issued {C M : Type} (s : State K C M) : Option (Real.Branches K) :=
  match s.phase, s.incoming[s.nextSender]? with
  | .waiting _, some (.inl t) => some t
  | _, _ => none

def cut (s : St P) : Execution.Command (Ideal.Input P.Message) (Network.Query P) →
    Option (Real.Branches K)
  | .network .deliverToSender => issued s
  | _ => none

def party {C M : Type} (i : Fin 2) (q : Ideal.Input M) (s : State K C M) :
    Option (Ideal.Output M) × State K C M :=
  match i.val,q,s.phase with
  | 0,.offer l r,.waiting none => (none,{s with phase := .waiting (some (fun b => Ideal.select l r b))})
  | _,_,_ => (none,s)

def wire (s : St P) : Network.Query P → Network.Reply P × St P
  | .readSender j => (.senderPacket ((notices P s)[j]?),s)
  | .readReceiver j => (.receiverPacket (s.incoming[j]?.map unpack),s)
  | .injectSender _ => (.denied,s)
  | .injectReceiver packet => (.ok,{s with incoming := s.incoming.push (pack packet)})
  | .deliverToReceiver =>
    if s.nextReceiver < (notices P s).size then (.ok,{s with nextReceiver := s.nextReceiver+1})
    else (.unavailable,s)
  | .deliverToSender =>
    match s.incoming[s.nextSender]? with
    | none => (.unavailable,s)
    | some _ => (.ok,{s with nextSender := s.nextSender+1, phase := .closed})

def route (s : St P) := Execution.route ({1} : Finset (Fin 2)) party (fun q t => wire (P := P) t q) s

variable [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge]
variable (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P)

private theorem party_agrees (s : St P) (i : Fin 2) (q : Ideal.Input P.Message) :
    Network.partyStep {1} i q (native P ρ σ s) = Prod.map id (native P ρ σ) (party i q s) := by
  rcases s with ⟨φ,log,ns,nr⟩
  fin_cases i <;> cases q <;> cases φ with
  | closed => rfl
  | waiting m => cases m <;> rfl

private theorem wire_agrees (s : St P) (q : Network.Query P)
    (h : cut s (.network q) = none) :
    Network.netStep {1} q (native P ρ σ s) = Prod.map id (native P ρ σ) (wire s q) := by
  cases q with
  | readSender j => rfl
  | readReceiver j => simp [Network.netStep,native,wire]
  | injectSender => rfl
  | injectReceiver p => simp [Network.netStep,wire,native,unpack_pack]; rfl
  | deliverToReceiver =>
    by_cases within : s.nextReceiver < (notices P s).size
    · simp [Network.netStep,Network.deliverToReceiver,native,wire,within]; rfl
    · simp [Network.netStep,Network.deliverToReceiver,native,wire,within]
  | deliverToSender =>
    rcases s with ⟨φ,log,ns,nr⟩
    cases key : log[ns]? with
    | none => simp [Network.netStep,Network.deliverToSender,native,wire,key]
    | some pkt =>
      cases pkt with
      | inl t =>
        cases φ with
        | waiting m => simp [cut,issued,key] at h
        | closed => simp [Network.netStep,Network.deliverToSender,native,wire,notices,key,
            unpack,Network.senderActivate,Real.senderStep]
      | inr t =>
        cases φ <;> simp [Network.netStep,Network.deliverToSender,native,wire,notices,key,
          unpack,Network.senderActivate,Real.senderStep]

/-- The only command that needs the honest tapes or table is precisely the cut. -/
theorem route_agrees (s : St P) (q : Execution.Command (Ideal.Input P.Message) (Network.Query P))
    (before : cut s q = none) :
    Execution.real P {1} (native P ρ σ s) q = Prod.map id (native P ρ σ) (route s q) := by
  cases q with
  | network req =>
    simp only [Execution.real, Execution.route, route]
    rw [wire_agrees ρ σ s req before]; cases wire s req; rfl
  | honestParty i x =>
    by_cases hi : i ∈ ({1} : Finset (Fin 2))
    · simp [Execution.real,Execution.route,route,hi]
    · simp only [Execution.real,Execution.route,route,hi,↓reduceIte]
      rw [party_agrees]; cases party i x s; rfl
  | corruptParty i x =>
    by_cases hi : i ∈ ({1} : Finset (Fin 2))
    · simp only [Execution.real,Execution.route,route,hi,↓reduceIte]
      rw [party_agrees]; cases party i x s; rfl
    · simp [Execution.real,Execution.route,route,hi]

end EchoOT.ReceiverBeforeFlight
