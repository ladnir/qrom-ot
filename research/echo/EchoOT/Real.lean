module

public import Mathlib.Algebra.Group.Basic

/-!
# The four flights of one packed Echo OT

The endpoints use one fixed session, matrix and oracle table. The caller
supplies the parties' private random tapes. A typed incoming packet has
already passed decoding and shape checks; malformed or missing packets can
be submitted as a failure. The sender may receive its inputs before the
addresses, while waiting for the echo, or after a valid echo.
-/

public section

namespace EchoOT.Real

abbrev Branches (X : Type) := Bool → X

/-- The setup, lengths, session and proof domain are fixed by the instance.
The two ciphertext types allow distinct challenge and payload lengths. -/
structure Primitives (K : Type) where
  Secret : Type
  Error : Type
  Challenge : Type
  Message : Type
  ChallengeCipher : Type
  MessageCipher : Type
  ChallengeCoins : Type
  MessageCoins : Type
  Proof : Type
  ProofCoins : Type
  H : K → K
  normalKey : Secret → Error → K
  encC : K → Challenge → ChallengeCoins → ChallengeCipher
  decC : Secret → ChallengeCipher → Challenge
  encM : K → Message → MessageCoins → MessageCipher
  decM : Secret → MessageCipher → Message
  /-- Statement: addresses, reconstructed keys, and both ciphertexts.
  Witness: common challenge and both encryption coins. -/
  prove : Branches K → Branches K → Branches ChallengeCipher →
    Challenge → Branches ChallengeCoins → ProofCoins → Proof
  verify : Branches K → Branches K → Branches ChallengeCipher → Proof → Bool

variable {K : Type} [AddCommGroup K]

structure ReceiverTape (P : Primitives K) where
  secret : P.Secret
  error : P.Error
  opposite : K

structure SenderTape (P : Primitives K) where
  challenge : P.Challenge
  challengeCoins : Branches P.ChallengeCoins
  proofCoins : P.ProofCoins
  messageCoins : Branches P.MessageCoins

def addresses (P : Primitives K) (ρ : ReceiverTape P) (b : Bool) : Branches K :=
  fun i => if i = b then P.normalKey ρ.secret ρ.error - P.H ρ.opposite else ρ.opposite

@[expose] def keys (P : Primitives K) (t : Branches K) : Branches K :=
  fun i => t i + P.H (t (!i))

theorem chosen_key (P : Primitives K) (ρ : ReceiverTape P) (b : Bool) :
    keys P (addresses P ρ b) b = P.normalKey ρ.secret ρ.error := by
  cases b <;> simp [keys, addresses]

@[expose] def challengeCiphertexts (P : Primitives K) (t : Branches K) (σ : SenderTape P) :
    Branches P.ChallengeCipher :=
  fun i => P.encC (keys P t i) σ.challenge (σ.challengeCoins i)

def proofFor (P : Primitives K) (t : Branches K) (σ : SenderTape P) : P.Proof :=
  P.prove t (keys P t) (challengeCiphertexts P t σ) σ.challenge σ.challengeCoins σ.proofCoins

/-- The proof binds both ciphertexts and both reconstructed keys to the submitted addresses. -/
theorem proofFor_eq (P : Primitives K) (t : Branches K) (σ : SenderTape P) :
    proofFor P t σ =
      P.prove t (keys P t) (challengeCiphertexts P t σ) σ.challenge σ.challengeCoins σ.proofCoins := by
  simp only [proofFor]

def messageCiphertexts (P : Primitives K) (t : Branches K) (σ : SenderTape P)
    (messages : Branches P.Message) : Branches P.MessageCipher :=
  fun i => P.encM (keys P t i) (messages i) (σ.messageCoins i)

inductive FromReceiver (P : Primitives K) where
  | addresses (t : Branches K)
  | echo (value : P.Challenge)

inductive FromSender (P : Primitives K) where
  | challenge (c : Branches P.ChallengeCipher) (proof : P.Proof)
  | payloads (c : Branches P.MessageCipher)

inductive SenderState (P : Primitives K) where
  | waitAddresses (offer : Option (Branches P.Message))
  | waitEcho (t : Branches K) (offer : Option (Branches P.Message))
  | waitOffer (t : Branches K)
  | closed

inductive ReceiverState (P : Primitives K) where
  | waitChoice
  | waitChallenge (b : Bool) (t : Branches K)
  | waitPayloads (b : Bool)
  | closed

inductive SenderEvent (P : Primitives K) where
  | offer (messages : Branches P.Message)
  | incoming (packet : FromReceiver P)
  | failure

inductive ReceiverEvent (P : Primitives K) where
  | choose (b : Bool)
  | incoming (packet : FromSender P)
  | failure

inductive SenderAction (P : Primitives K) where
  | idle
  | send (packet : FromSender P)
  | abort

inductive ReceiverAction (P : Primitives K) where
  | idle
  | send (packet : FromReceiver P)
  | deliver (value : P.Message)
  | abort

variable [DecidableEq K] (P : Primitives K) [DecidableEq P.Challenge]

def senderStep (σ : SenderTape P) (s : SenderState P) (event : SenderEvent P) :
    SenderAction P × SenderState P :=
  match s, event with
  | .closed, _ => (.idle, .closed)
  | .waitAddresses none, .offer m => (.idle, .waitAddresses (some m))
  | .waitEcho t none, .offer m => (.idle, .waitEcho t (some m))
  | .waitOffer t, .offer m => (.send (.payloads (messageCiphertexts P t σ m)), .closed)
  | _, .offer _ => (.idle, s)
  | .waitAddresses offer, .incoming (.addresses t) =>
    if t false = t true then (.abort, .closed)
    else (.send (.challenge (challengeCiphertexts P t σ) (proofFor P t σ)), .waitEcho t offer)
  | .waitEcho t offer, .incoming (.echo x) =>
    if x ≠ σ.challenge then (.abort, .closed)
    else match offer with
    | none => (.idle, .waitOffer t)
    | some m => (.send (.payloads (messageCiphertexts P t σ m)), .closed)
  | _, _ => (.abort, .closed)

def receiverStep (ρ : ReceiverTape P) (s : ReceiverState P) (event : ReceiverEvent P) :
    ReceiverAction P × ReceiverState P :=
  match s, event with
  | .closed, _ => (.idle, .closed)
  | .waitChoice, .choose b =>
    let t := addresses P ρ b
    if t false = t true then (.abort, .closed)
    else (.send (.addresses t), .waitChallenge b t)
  | _, .choose _ => (.idle, s)
  | .waitChallenge b t, .incoming (.challenge c π) =>
    if P.verify t (keys P t) c π then (.send (.echo (P.decC ρ.secret (c b))), .waitPayloads b)
    else (.abort, .closed)
  | .waitPayloads b, .incoming (.payloads c) => (.deliver (P.decM ρ.secret (c b)), .closed)
  | _, _ => (.abort, .closed)

omit [DecidableEq P.Challenge] in
theorem failed_proof (ρ : ReceiverTape P) (b : Bool) (t : Branches K)
    (c : Branches P.ChallengeCipher) (π : P.Proof) (reject : P.verify t (keys P t) c π = false) :
    receiverStep P ρ (.waitChallenge b t) (.incoming (.challenge c π)) = (.abort, .closed) := by
  simp [receiverStep, reject]

/-- Flight two is the same packet whether or not the sender knows its inputs,
and for every pair it might already hold. -/
theorem challenge_independent_of_offer (σ : SenderTape P) (t : Branches K)
    (first second : Option (Branches P.Message)) :
    (senderStep P σ (.waitAddresses first) (.incoming (.addresses t))).1 =
      (senderStep P σ (.waitAddresses second) (.incoming (.addresses t))).1 := by
  by_cases h : t false = t true <;> simp [senderStep, h]

theorem equal_addresses_rejected (σ : SenderTape P) (t : Branches K)
    (offer : Option (Branches P.Message)) (equal : t false = t true) :
    senderStep P σ (.waitAddresses offer) (.incoming (.addresses t)) = (.abort, .closed) := by
  simp [senderStep, equal]

/-- Distinct addresses trigger the confirmation flight and preserve the sender's pending inputs. -/
theorem distinct_addresses_accepted (σ : SenderTape P) (t : Branches K)
    (offer : Option (Branches P.Message)) (distinct : t false ≠ t true) :
    senderStep P σ (.waitAddresses offer) (.incoming (.addresses t)) =
      (.send (.challenge (challengeCiphertexts P t σ) (proofFor P t σ)), .waitEcho t offer) := by
  cases offer <;> simp only [senderStep, distinct, ↓reduceIte]

theorem wrong_echo (σ : SenderTape P) (t : Branches K) (offer : Option (Branches P.Message))
    (x : P.Challenge) (wrong : x ≠ σ.challenge) :
    senderStep P σ (.waitEcho t offer) (.incoming (.echo x)) = (.abort, .closed) := by
  simp [senderStep, wrong]

theorem correct_echo_before_offer (σ : SenderTape P) (t : Branches K) :
    senderStep P σ (.waitEcho t none) (.incoming (.echo σ.challenge)) = (.idle, .waitOffer t) := by
  simp [senderStep]

/-- All laws are pointwise in the indicated tapes, including the two sets
of encryption coins. -/
structure Correct (P : Primitives K) : Prop where
  complete : ∀ t σ, P.verify t (keys P t) (challengeCiphertexts P t σ) (proofFor P t σ) = true
  decryptChallenge : ∀ s e x ρ, P.decC s (P.encC (P.normalKey s e) x ρ) = x
  decryptMessage : ∀ s e m ρ, P.decM s (P.encM (P.normalKey s e) m ρ) = m

inductive OfferTime where
  | beforeAddresses
  | beforeEcho
  | afterEcho
  deriving DecidableEq

/-- Relay the four emitted packets and return the receiver's local output.
An unexpected action, abort, or missing output returns `none`. -/
def runHonest (ρ : ReceiverTape P) (σ : SenderTape P) (b : Bool) (m : Branches P.Message)
    (time : OfferTime) : Option P.Message := Id.run do
  let s₀ : SenderState P := .waitAddresses none
  let s₀ := if time = .beforeAddresses then (senderStep P σ s₀ (.offer m)).2 else s₀
  let (.send f₁, r₁) := receiverStep P ρ .waitChoice (.choose b) | return none
  let (.send f₂, s₂) := senderStep P σ s₀ (.incoming f₁) | return none
  let s₂ := if time = .beforeEcho then (senderStep P σ s₂ (.offer m)).2 else s₂
  let (.send f₃, r₃) := receiverStep P ρ r₁ (.incoming f₂) | return none
  let (action, s₃) := senderStep P σ s₂ (.incoming f₃)
  let action := if time = .afterEcho then
      match action with
      | .idle => (senderStep P σ s₃ (.offer m)).1
      | _ => .abort
    else action
  let .send f₄ := action | return none
  let (.deliver result, _) := receiverStep P ρ r₃ (.incoming f₄) | return none
  return some result

theorem honest_round_trip (correct : Correct P) (ρ : ReceiverTape P) (σ : SenderTape P)
    (b : Bool) (m : Branches P.Message) (time : OfferTime)
    (usable : addresses P ρ b false ≠ addresses P ρ b true) :
    runHonest P ρ σ b m time = some (m b) := by
  have echo : P.decC ρ.secret (challengeCiphertexts P (addresses P ρ b) σ b) = σ.challenge := by
    simp [challengeCiphertexts, chosen_key, correct.decryptChallenge]
  have delivery : P.decM ρ.secret (messageCiphertexts P (addresses P ρ b) σ m b) = m b := by
    simp [messageCiphertexts, chosen_key, correct.decryptMessage]
  cases time <;> simp [runHonest, receiverStep, senderStep, usable, correct.complete, echo, delivery]

end EchoOT.Real
