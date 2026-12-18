import QromOT.Efficiency.Setup.Uniform

/-! # W3: setup word format for a growing typed table

The binary `CertifiedSetupWords` presents the stamped setup port of one parameter family
`Value (P := P k)`. This file gives the same format for an arbitrary security-dependent typed
table `V k : X k → Type`, parametrized by an injective word code `entry k` of its entries
`Σ x, V k x` (a programming batch carries such entries and no session):

* an evaluation is the framed origin word (`originEnc`) on channel `false`;
* a programming request is the framed origin word followed by the framed entry words
  (`encList (entry k)`) on channel `true`;
* an evaluation reply is empty, a programming reply is one bit.

Normalization re-encodes the origin and discards the frames that are not entry words, so a
uniform validator of entry words (`valid`) gives uniform normalization, and the lending card
(the gate width on an evaluation, zero on a write) is uniform given a unary gate-width program.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.SetupWords

open Cslib Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited)
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (Request Lend Reply)
open QromOT.BatchOT.Global (Session)
open QromOT.BatchOT.Global.CertifiedSetupWords (originEnc originDecode originDecode_enc originNorm
  originNorm_eq inCode inCode_poly inCode_eq_isSome partialInv_some UniformQuery encUniformQuery)

variable {X : ℕ → Type} {V : (k : ℕ) → X k → Type} {Sid : Type} [Session Sid]
  (entry : ∀ k, (Σ x : X k, V k x) ↪ List Bool)

/-- A stamped setup request at the parameter `k`. -/
abbrev Query (V : (k : ℕ) → X k → Type) (Sid : Type) (k : ℕ) :=
  Caller (Position Sid 2) × Request (V k)

/-- The validity test of entry words, uniform in the parameter. -/
abbrev EntryValidation : Prop :=
  ComputableInPolyTime (fun x : ℕ × List Bool => inCode (entry x.1) x.2)
    (encProd encUnary encBits) encBool

/-- The channel bit is false for a coherent evaluation and true for a write. -/
def channel {k : ℕ} : Query V Sid k → Bool
  | (_, .eval) => false
  | (_, .program _) => true

def request (k : ℕ) : Query V Sid k → List Bool
  | (c, .eval) => delimit (originEnc Sid c)
  | (c, .program w) => delimit (originEnc Sid c) ++ encList (entry k) w

/-- A batch is the framed list of its entries; malformed frames are discarded. -/
def writesDecode (k : ℕ) (w : List Bool) : Writes (V k) :=
  (frames w).filterMap (Function.partialInv (entry k))

@[simp] theorem writesDecode_enc (k : ℕ) (xs : Writes (V k)) :
    writesDecode entry k (encList (entry k) xs) = xs := by
  rw [writesDecode, frames_encList]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Function.partialInv_left (entry k).injective]

def decodeQuery (k : ℕ) (c : Bool) (w : List Bool) : Query V Sid k :=
  (originDecode Sid (undelimit w),
    if c then .program (writesDecode entry k (dropDelimited w)) else .eval)

@[simp] theorem decodeQuery_request (k : ℕ) (q : Query V Sid k) :
    decodeQuery entry k (channel q) (request entry k q) = q := by
  rcases q with ⟨c, q⟩
  cases q <;> simp [decodeQuery, channel, request]

@[simp] theorem channel_decodeQuery (k : ℕ) (c : Bool) (w : List Bool) :
    channel (decodeQuery (Sid := Sid) entry k c w) = c := by
  cases c <;> rfl

def writesNorm (k : ℕ) (w : List Bool) : List Bool :=
  encList encBits ((frames w).filter (inCode (entry k)))

theorem writesNorm_eq (k : ℕ) (w : List Bool) :
    writesNorm entry k w = encList (entry k) (writesDecode entry k w) := by
  unfold writesNorm writesDecode
  rw [encList_eq_encList_bits_map (entry k)]
  apply congrArg (fun l : List (List Bool) => encList encBits l)
  induction frames w with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons, List.filterMap_cons, inCode_eq_isSome]
    cases h : Function.partialInv (entry k) a with
    | none => simpa [h] using ih
    | some x =>
      simp only [Option.isSome_some, ite_true, List.map_cons]
      rw [ih, partialInv_some (entry k) a x h]

def requestNorm (k : ℕ) (c : Bool) (w : List Bool) : List Bool :=
  delimit (originNorm Sid (undelimit w)) ++ if c then writesNorm entry k (dropDelimited w) else []

theorem requestNorm_eq (k : ℕ) (c : Bool) (w : List Bool) :
    requestNorm (Sid := Sid) entry k c w = request entry k (decodeQuery (Sid := Sid) entry k c w) := by
  cases c <;> simp [requestNorm, request, decodeQuery, originNorm_eq, writesNorm_eq]

variable {entry}

/-- **Uniform request normalization** from a uniform entry validator. -/
theorem uniform_requestNorm (valid : EntryValidation entry) :
    ComputableInPolyTime (fun x : UniformQuery => requestNorm (Sid := Sid) entry x.1 x.2.1 x.2.2)
      encUniformQuery encBits := by
  have hk : ComputableInPolyTime (Prod.fst : UniformQuery → ℕ) encUniformQuery encUnary :=
    ComputableInPolyTime.fst _ _
  have hx : ComputableInPolyTime (Prod.snd : UniformQuery → Bool × List Bool) encUniformQuery
      (encProd (encFinite Bool) encBits) := ComputableInPolyTime.snd _ _
  have hc : ComputableInPolyTime (fun x : UniformQuery => x.2.1) encUniformQuery (encFinite Bool) :=
    (ComputableInPolyTime.fst _ _).comp hx
  have hw : ComputableInPolyTime (fun x : UniformQuery => x.2.2) encUniformQuery encBits :=
    (ComputableInPolyTime.snd _ _).comp hx
  have ho : ComputableInPolyTime (originNorm Sid) encBits encBits :=
    (inCode_poly (originEnc Sid)).ite ComputableInPolyTime.id' (ComputableInPolyTime.const _)
  have htail : ComputableInPolyTime (fun x : UniformQuery =>
      writesNorm entry x.1 (dropDelimited x.2.2)) encUniformQuery encBits := by
    refine (ComputableInPolyTime.filterWith valid hk
      (computableInPolyTime_frames.comp (ComputableInPolyTime.dropDelimited.comp hw))).of_enc_eq ?_
    intro x
    rfl
  have hs : ComputableInPolyTime (fun x : UniformQuery =>
      if x.2.1 then writesNorm entry x.1 (dropDelimited x.2.2) else []) encUniformQuery encBits := by
    apply ComputableInPolyTime.finite_cases (tag := fun x : UniformQuery => x.2.1)
      (branch := fun c x => if c then writesNorm entry x.1 (dropDelimited x.2.2) else []) hc
    intro c
    cases c
    · exact ComputableInPolyTime.const _
    · exact htail
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.delimit.comp (ho.comp (ComputableInPolyTime.undelimit.comp hw))) hs

/-- At a fixed parameter the uniform program runs with a constant first input. -/
theorem requestNorm_poly (valid : EntryValidation entry) (k : ℕ) :
    ComputableInPolyTime (fun x : Bool × List Bool => requestNorm (Sid := Sid) entry k x.1 x.2)
      (encProd (encFinite Bool) encBits) encBits :=
  (uniform_requestNorm valid).comp ((ComputableInPolyTime.const k).prod ComputableInPolyTime.id')

variable (entry)

def reply {k : ℕ} : (q : Query V Sid k) → Stamped (Position Sid 2) (Reply (V k)) q ↪ List Bool
  | (_, .eval) => ⟨fun _ => [], fun _ _ _ => Subsingleton.elim _ _⟩
  | (_, .program _) => encBool

def decodeReply {k : ℕ} : (q : Query V Sid k) → List Bool → Stamped (Position Sid 2) (Reply (V k)) q
  | (_, .eval), _ => ()
  | (_, .program _), w => w.headD false

def replyNorm : Bool → List Bool → List Bool
  | false, _ => []
  | true, w => encBool (w.headD false)

omit [Session Sid] in
theorem decodeReply_reply {k : ℕ} (q : Query V Sid k) (r : Stamped (Position Sid 2) (Reply (V k)) q) :
    decodeReply q (reply q r) = r := by
  rcases q with ⟨c, _ | w⟩ <;> rfl

omit [Session Sid] in
theorem reply_decodeReply {k : ℕ} (q : Query V Sid k) (w : List Bool) :
    reply q (decodeReply q w) = replyNorm (channel q) w := by
  rcases q with ⟨c, _ | b⟩ <;> rfl

theorem replyNorm_poly :
    ComputableInPolyTime (fun x : Bool × List Bool => replyNorm x.1 x.2)
      (encProd (encFinite Bool) encBits) encBits :=
  QromOT.BatchOT.Global.CertifiedSetupWords.replyNorm_poly

omit [Session Sid] in
/-- Replies are at most one bit. -/
theorem length_reply_le {k : ℕ} (q : Query V Sid k) (r : Stamped (Position Sid 2) (Reply (V k)) q) :
    (reply q r).length ≤ 1 := by
  rcases q with ⟨c, _ | w⟩
  · exact Nat.zero_le _
  · exact le_of_eq rfl

/-- **The word interface** of the stamped setup port. -/
def words (valid : EntryValidation entry) :
    DepWordInterface (fun k => Stamped (Position Sid 2) (Reply (V k))) where
  Channel := Bool
  channel _ := channel
  request := request entry
  decodeQuery := decodeQuery entry
  decodeQuery_request := decodeQuery_request entry
  reply _ := reply
  decodeReply _ := decodeReply
  decodeReply_reply _ := decodeReply_reply
  replyNormalize _ := replyNorm
  reply_decodeReply _ := reply_decodeReply
  computable_replyNormalize _ := replyNorm_poly
  requestNormalize := requestNorm entry
  request_decodeQuery k c w :=
    ⟨channel_decodeQuery entry k c w, (requestNorm_eq entry k c w).symm⟩
  computable_requestNormalize k := requestNorm_poly valid k

/-- The number of lent wires: the gate width `g k` on an evaluation, none on a write. -/
def card (g : ℕ → ℕ) (k : ℕ) (q : Query V Sid k) : ℕ :=
  match q.2 with
  | .eval => g k
  | .program _ => 0

/-- Lent wires in their own order. -/
def lend (a b : ℕ → ℕ) (k : ℕ) (q : Query V Sid k) :
    Stamped (Position Sid 2) (Lend (V := V k) (a k) (b k)) q ≃ Fin (card (fun k => a k + b k) k q) :=
  match q with
  | (_, .eval) => Equiv.refl _
  | (_, .program _) => Equiv.equivOfIsEmpty Empty (Fin 0)

/-- **The presentation** of the stamped setup port. -/
def presentation (valid : EntryValidation entry) (a b : ℕ → ℕ) :
    Computational.Presentation (fun k => Stamped (Position Sid 2) (Lend (V := V k) (a k) (b k)))
      (fun k => Stamped (Position Sid 2) (Reply (V k))) where
  words := words entry valid
  card := card (fun k => a k + b k)
  lend := lend a b

theorem uniformNormalization (valid : EntryValidation entry) :
    (words (Sid := Sid) entry valid).UniformNormalization :=
  ⟨uniform_requestNorm valid, replyNorm_poly.comp (ComputableInPolyTime.snd _ _)⟩

/-- The uniform lending clock from a unary gate-width program. -/
theorem uniform_lendCard (valid : EntryValidation entry) (g : ℕ → ℕ)
    (width : ComputableInPolyTime g encUnary encUnary) :
    ComputableInPolyTime (fun x : UniformQuery =>
      card (V := V) (Sid := Sid) g x.1 ((words entry valid).decodeQuery x.1 x.2.1 x.2.2))
      encUniformQuery encUnary := by
  have hk : ComputableInPolyTime (Prod.fst : UniformQuery → ℕ) encUniformQuery encUnary :=
    ComputableInPolyTime.fst _ _
  have hc : ComputableInPolyTime (fun x : UniformQuery => x.2.1) encUniformQuery (encFinite Bool) :=
    (ComputableInPolyTime.fst (encFinite Bool) encBits).comp (ComputableInPolyTime.snd _ _)
  apply ComputableInPolyTime.finite_cases (tag := fun x : UniformQuery => x.2.1)
    (branch := fun c x => card (V := V) (Sid := Sid) g x.1
      ((words entry valid).decodeQuery x.1 c x.2.2)) hc
  intro c
  cases c
  · exact width.comp hk
  · exact ComputableInPolyTime.const 0

theorem hasLendCard {n : ℕ} (valid : EntryValidation entry) (a b : ℕ → ℕ)
    (width : ComputableInPolyTime (fun k => a k + b k) encUnary encUnary) :
    HasLendCard n (presentation (Sid := Sid) entry valid a b).words
      (presentation (Sid := Sid) entry valid a b).card := by
  have hk : ComputableInPolyTime (fun x : PPTParam n => x.secParam) (encPPTParam n) encUnary := by
    fun_prop
  exact (uniform_lendCard entry valid _ width).comp
    ((hk.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))

end QromOT.BatchOT.Grouped.Lattice.FourWay.SetupWords
