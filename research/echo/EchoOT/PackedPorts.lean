module

public import EchoOT.PackedCodec

/-!
# The native ports of the packed single OT

All packet variants have disjoint tags. Proof values use the supplied generic proof
format. Oracle writes contain one physical address and a value of its dependent type.
-/
public section
namespace EchoOT.PackedPorts
open LocalUC PackedCodec PackedCodec.Format Turing.MultiTapeTM
variable {K M : Type} {P : Real.Primitives K}

private def inputEquiv : Ideal.Input M ≃ (M × M) ⊕ Bool ⊕ Bool where
  toFun
    | .offer l r => .inl (l,r)
    | .choose b => .inr (.inl b)
    | .abort => .inr (.inr false)
    | .poll => .inr (.inr true)
  invFun
    | .inl (l,r) => .offer l r
    | .inr (.inl b) => .choose b
    | .inr (.inr false) => .abort
    | .inr (.inr true) => .poll
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨l,r⟩ | (b | (_ | _)) <;> rfl

private def outputEquiv : Ideal.Output M ≃ Option M :=
  ⟨fun | .received m => some m | .aborted => none,
   fun | some m => .received m | none => .aborted,
   fun v => by cases v <;> rfl,fun v => by cases v <;> rfl⟩

def input (m : Format M) := (mapped inputEquiv (sum (pair m m) (sum bit bit))).checked
def output (m : Format M) := (mapped outputEquiv (optional m)).checked

private def scheduleEquiv : Ideal.Schedule ≃ Bool :=
  ⟨fun | .status => false | .release => true,fun | false => .status | true => .release,
   fun s => by cases s <;> rfl,fun b => by cases b <;> rfl⟩

private def readinessEquiv : Ideal.Readiness ≃ Option Bool :=
  ⟨fun | .waiting => none | .receiverStarted => some false | .ready => some true,
   fun | none => .waiting | some false => .receiverStarted | some true => .ready,
   fun s => by cases s <;> rfl,fun b => by rcases b with _ | (_ | _) <;> rfl⟩

def schedule := (mapped scheduleEquiv bit).checked
def readiness := (mapped readinessEquiv (optional bit)).checked

private def fromSEquiv : Real.FromSender P ≃ (Real.Branches P.ChallengeCipher × P.Proof) ⊕ Real.Branches P.MessageCipher :=
  ⟨fun | .challenge c π => .inl (c,π) | .payloads c => .inr c,
   fun | .inl (c,π) => .challenge c π | .inr c => .payloads c,
   fun s => by cases s <;> rfl,fun s => by rcases s with ⟨c,π⟩ | c <;> rfl⟩

private def fromREquiv : Real.FromReceiver P ≃ Real.Branches K ⊕ P.Challenge :=
  ⟨fun | .addresses t => .inl t | .echo r => .inr r,
   fun | .inl t => .addresses t | .inr r => .echo r,
   fun s => by cases s <;> rfl,fun s => by cases s <;> rfl⟩

private def senderWireEquiv : Network.SenderWire P ≃ Option (Real.FromSender P) :=
  ⟨fun | .packet p => some p | .abort => none, fun | some p => .packet p | none => .abort,
   fun s => by cases s <;> rfl,fun s => by cases s <;> rfl⟩

private def queryEquiv : Network.Query P ≃ ((ℕ ⊕ ℕ) ⊕ Bool) ⊕ (Real.FromSender P ⊕ Real.FromReceiver P) where
  toFun
    | .readSender i => .inl (.inl (.inl i))
    | .readReceiver i => .inl (.inl (.inr i))
    | .deliverToSender => .inl (.inr false)
    | .deliverToReceiver => .inl (.inr true)
    | .injectSender p => .inr (.inl p)
    | .injectReceiver p => .inr (.inr p)
  invFun
    | .inl (.inl (.inl i)) => .readSender i
    | .inl (.inl (.inr i)) => .readReceiver i
    | .inl (.inr false) => .deliverToSender
    | .inl (.inr true) => .deliverToReceiver
    | .inr (.inl p) => .injectSender p
    | .inr (.inr p) => .injectReceiver p
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ((i | i) | (_ | _)) | (p | p) <;> rfl

private def replyEquiv : Network.Reply P ≃
    (Option (Network.SenderWire P) ⊕ Option (Real.FromReceiver P)) ⊕ Option Bool where
  toFun
    | .senderPacket p => .inl (.inl p)
    | .receiverPacket p => .inl (.inr p)
    | .ok => .inr none
    | .unavailable => .inr (some false)
    | .denied => .inr (some true)
  invFun
    | .inl (.inl p) => .senderPacket p
    | .inl (.inr p) => .receiverPacket p
    | .inr none => .ok
    | .inr (some false) => .unavailable
    | .inr (some true) => .denied
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (p | p) | (_ | (_ | _)) <;> rfl

def cipher (q n len g : ℕ) [NeZero q] : Format (ReceiverSwitch.Cipher q n len g) :=
  let row := vector (PackedRegev.Columns len g) (residue q)
  pair (vector n row) row

def query (s : Format (Real.FromSender P)) (r : Format (Real.FromReceiver P)) :=
  (mapped queryEquiv (sum (sum (sum binaryNat binaryNat) bit) (sum s r))).checked

def reply (s : Format (Real.FromSender P)) (r : Format (Real.FromReceiver P)) :=
  (mapped replyEquiv (sum (sum (optional (mapped senderWireEquiv (optional s))) (optional r)) (optional bit))).checked

def dependent {α : Type} {β : α → Type} (f : Format α) (g : ∀ a, Format (β a)) : Format (Σ a, β a) := by
  let encode : (Σ a, β a) → Word := fun ⟨a,b⟩ => encPair encBits encBits (f.enc a, (g a).enc b)
  let read (w : Word) : Option (Σ a, β a) := do
    let a ← f.read (unframe w)
    return ⟨a, ← (g a).read (dropFrame w)⟩
  have inverse (x : Σ a, β a) : read (encode x) = some x := by
    rcases x with ⟨a,b⟩
    simp [read,encode,f.roundtrip,(g a).roundtrip]
  exact ⟨⟨encode,fun a b h => Option.some.inj (by simpa only [inverse] using congrArg read h)⟩,read,inverse⟩

variable (p : PackedInstance.Parameters)
  {Q V Proof PC SC Pad : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (Q i)]
  (B : PackedInstance.Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
attribute [local instance] PackedInstance.Parameters.prime
variable (proof : ∀ i, Format (Proof i)) (value : ∀ i, Format (V i))

private def fieldAnswer (i : ℕ) : (a : ProofDomains.Label (p.Keys i) (Q i) (Pad i)) →
    Format (ProofDomains.Answer (V i) a)
  | .inl _ => vector (p.rows i) (residue (p.q i))
  | .inr (.inl _) => value i
  | .inr (.inr _) => unit

def ports : PackedInstance.Ports p B D where
  setup i := (vector (p.rows i) (vector (p.dim i) (residue (p.q i)))).enc
  input i := input (bits (p.message i))
  output i := output (bits (p.message i))
  query i A := query (P := PackedInstance.primitives p B i A)
    (mapped fromSEquiv (sum (pair (branches (cipher (p.q i) (p.dim i) (p.challenge i) (p.packing i))) (proof i))
      (branches (cipher (p.q i) (p.dim i) (p.message i) (p.packing i)))))
    (mapped fromREquiv (sum (branches (vector (p.rows i) (residue (p.q i)))) (bits (p.challenge i))))
  reply i A := reply (P := PackedInstance.primitives p B i A)
    (mapped fromSEquiv (sum (pair (branches (cipher (p.q i) (p.dim i) (p.challenge i) (p.packing i))) (proof i))
      (branches (cipher (p.q i) (p.dim i) (p.message i) (p.packing i)))))
    (mapped fromREquiv (sum (branches (vector (p.rows i) (residue (p.q i)))) (bits (p.challenge i))))
  schedule := schedule
  readiness := readiness
  program i := (dependent (bits (D i).addressWidth) (fun a => fieldAnswer p value i ((D i).label a))).checked

end EchoOT.PackedPorts
