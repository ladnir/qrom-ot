module

public import EchoOT.NativeReplayCuts
import all EchoOT.Network
import all EchoOT.Real
import all EchoOT.Execution

/-!
# The corrupt-sender prefix before the honest receiver chooses

A corrupt sender may fill its outgoing queue and may append one explicit abort.
The honest receiver has no output, and a delivery to it retains the queued packet,
until the environment chooses a bit. The prefix therefore needs no honest tapes or
table lookups for its routing.
-/
public section
namespace EchoOT.SenderBeforeChoice
open LocalUC
variable {K : Type} {P : Real.Primitives K}
abbrev Packet (CC MC Proof : Type) := Option ((Real.Branches CC × Proof) ⊕ Real.Branches MC)

structure State (CC MC Proof : Type) where
  outgoing : Array (Packet CC MC Proof) := #[]
  aborted : Bool := false

abbrev St (P : Real.Primitives K) := State P.ChallengeCipher P.MessageCipher P.Proof

def pack : Real.FromSender P → Packet P.ChallengeCipher P.MessageCipher P.Proof
  | .challenge c π => some (.inl (c,π))
  | .payloads c => some (.inr c)

def unpack : Packet P.ChallengeCipher P.MessageCipher P.Proof → Network.SenderWire P
  | none => .abort
  | some (.inl (c,π)) => .packet (.challenge c π)
  | some (.inr c) => .packet (.payloads c)

theorem unpack_pack (p : Real.FromSender P) : unpack (pack p) = .packet p := by cases p <;> rfl

def native (P : Real.Primitives K) (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P) (s : St P) :
    Network.State P where
  receiverTape := ρ
  senderTape := σ
  senderAborted := s.aborted
  fromSender := s.outgoing.map unpack

theorem native_initial (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P) :
    native P ρ σ {} = Network.initial (ρ,σ) := by simp [native,Network.initial]

def cut : Execution.Command (Ideal.Input P.Message) (Network.Query P) → Option Bool
  | .honestParty i (.choose b) => if i = 1 then some b else none
  | _ => none

def party {M CC MC Proof : Type} (i : Fin 2) (q : Ideal.Input M) (s : State CC MC Proof) :
    Option (Ideal.Output M) × State CC MC Proof :=
  match i.val,q with
  | 0,.abort => (none, if s.aborted then s else {aborted := true, outgoing := s.outgoing.push none})
  | _,_ => (none,s)

def wire (s : St P) : Network.Query P → Network.Reply P × St P
  | .readSender j => (.senderPacket (s.outgoing[j]?.map unpack),s)
  | .readReceiver _ => (.receiverPacket none,s)
  | .deliverToSender | .deliverToReceiver => (.unavailable,s)
  | .injectReceiver _ => (.denied,s)
  | .injectSender p => if s.aborted then (.unavailable,s) else (.ok,{s with outgoing := s.outgoing.push (pack p)})

def route (s : St P) := Execution.route ({0} : Finset (Fin 2))
  (party (M := P.Message)) (fun q t => wire (P := P) t q) s

variable [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge]
variable (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P)

private theorem party_agrees (s : St P) (i : Fin 2) (q : Ideal.Input P.Message)
    (before : cut (P := P) (.honestParty i q) = none) :
    Network.partyStep {0} i q (native P ρ σ s) = Prod.map id (native P ρ σ) (party i q s) := by
  rcases s with ⟨log,ab⟩
  fin_cases i <;> cases q <;> cases ab <;>
    first | rfl | contradiction | (simp [cut] at before; done) |
      simp [native,party,Network.partyStep,Network.corruptAbort,unpack]

private theorem wire_agrees (s : St P) (q : Network.Query P) :
    Network.netStep {0} q (native P ρ σ s) = Prod.map id (native P ρ σ) (wire s q) := by
  cases q with
  | readSender j => simp [Network.netStep,native,wire]
  | readReceiver j => simp [Network.netStep,native,wire]
  | deliverToSender => rfl
  | deliverToReceiver =>
    simp [Network.netStep,Network.deliverToReceiver,native,wire]
    split <;> rfl
  | injectReceiver => rfl
  | injectSender p =>
    cases h : s.aborted <;> simp [Network.netStep,wire,native,h,unpack_pack]

theorem route_agrees (s : St P) (q : Execution.Command (Ideal.Input P.Message) (Network.Query P))
    (before : cut q = none) :
    Execution.real P {0} (native P ρ σ s) q = Prod.map id (native P ρ σ) (route s q) := by
  cases q with
  | network req =>
    simp only [Execution.real,Execution.route,route]
    rw [wire_agrees]; cases wire s req; rfl
  | honestParty i x =>
    by_cases hi : i ∈ ({0} : Finset (Fin 2))
    · simp [Execution.real,Execution.route,route,hi]
    · simp only [Execution.real,Execution.route,route,hi,↓reduceIte]
      rw [party_agrees ρ σ s i x before]; cases party i x s; rfl
  | corruptParty i x =>
    by_cases hi : i ∈ ({0} : Finset (Fin 2))
    · simp only [Finset.mem_singleton] at hi
      subst i
      have hc : cut (P := P) (.honestParty 0 x) = none := by cases x <;> rfl
      simp only [Execution.real,Execution.route,route,Finset.mem_singleton_self,↓reduceIte]
      rw [party_agrees ρ σ s 0 x hc]; cases party 0 x s; rfl
    · simp [Execution.real,Execution.route,route,hi]
end EchoOT.SenderBeforeChoice
