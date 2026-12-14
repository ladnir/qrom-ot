import QromOT.Efficiency.Setup.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! # Setup word normalization and deployment -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedSetupWords

open Cslib Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited)
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (Request)
open QromOT.BatchOTq AuthenticatedLayout

variable {P : Params} {Sid : Type} [Session Sid]

open Classical in
def inCode {α : Type} (enc : α ↪ List Bool) (w : List Bool) : Bool :=
  @decide (w ∈ Set.range enc) (Classical.propDecidable _)

theorem partialInv_some {α : Type} (enc : α ↪ List Bool) (w : List Bool) (x : α)
    (h : Function.partialInv enc w = some x) : enc x = w := by
  classical
  unfold Function.partialInv at h
  split at h
  next hx =>
    have hs := Option.some.inj h
    rw [← hs]
    exact Classical.choose_spec hx
  next => contradiction

theorem inCode_eq_isSome {α : Type} (enc : α ↪ List Bool) (w : List Bool) :
    inCode enc w = (Function.partialInv enc w).isSome := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [inCode, decide_eq_true_eq]
  constructor
  · rintro ⟨y, rfl⟩
    simp [Function.partialInv_left enc.injective]
  · generalize h : Function.partialInv enc w = r
    cases r with
    | none => simp
    | some x => exact fun _ => ⟨x, partialInv_some enc w x h⟩

/-- The per-fiber CSLib obligation has a finite-code proof. A uniformly
computable family needs a single growing-code validator, a separate property. -/
theorem inCode_poly {α : Type} [Finite α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (inCode enc) encBits encBool := by
  classical
  let _ := Fintype.ofFinite α
  let codes : List (List Bool) := (Finset.univ.toList : List α).map enc
  refine (ComputableInPolyTime.decide_mem
    (list := fun _ : List Bool => codes) (value := id)
    (ComputableInPolyTime.const codes) ComputableInPolyTime.id').of_enc_eq fun w => ?_
  congr 1
  simp [inCode, codes, Set.mem_range, eq_comm, id]

instance originFinite : Finite (Caller (Position Sid 2)) :=
  Finite.of_injective (originCode Sid).enc (originCode Sid).enc.injective

def originNorm (Sid : Type) [Session Sid] (w : List Bool) : List Bool :=
  if inCode (originEnc Sid) w then w else originEnc Sid .adversary

theorem originNorm_eq (w : List Bool) :
    originNorm Sid w = originEnc Sid (originDecode Sid w) := by
  unfold originNorm originDecode
  rw [inCode_eq_isSome]
  cases h : Function.partialInv (originEnc Sid) w with
  | none => rfl
  | some c => exact (partialInv_some (originEnc Sid) w c h).symm

def writesNorm (P : Params) (target : Sid) (w : List Bool) : List Bool :=
  encList encBits ((frames w).filter (inCode (entryEnc P target)))

theorem writesNorm_eq (target : Sid) (w : List Bool) :
    writesNorm P target w = encList (entryEnc P target) (writesDecode P target w) := by
  unfold writesNorm writesDecode
  rw [encList_eq_encList_bits_map (entryEnc P target)]
  apply congrArg (fun l : List (List Bool) => encList encBits l)
  induction frames w with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons, List.filterMap_cons, inCode_eq_isSome]
    simp only [entryDecode] at ih ⊢
    cases h : Function.partialInv (entryEnc P target) a with
    | none => simpa [h] using ih
    | some x =>
      simp only [Option.isSome_some, ite_true, List.map_cons]
      rw [ih, partialInv_some (entryEnc P target) a x h]

def requestNorm (P : Params) (target : Sid) (c : Bool) (w : List Bool) : List Bool :=
  delimit (originNorm Sid (undelimit w)) ++ if c then writesNorm P target (dropDelimited w) else []

theorem requestNorm_eq (target : Sid) (c : Bool) (w : List Bool) :
    requestNorm P target c w = request target (decodeQuery P target c w) := by
  cases c <;> simp [requestNorm, request, decodeQuery, originNorm_eq, writesNorm_eq]

theorem requestNorm_poly (target : Sid) :
    ComputableInPolyTime (fun x : Bool × List Bool => requestNorm P target x.1 x.2)
      (encProd (encFinite Bool) encBits) encBits := by
  let e := encProd (encFinite Bool) encBits
  have hp : ComputableInPolyTime Prod.snd e encBits := ComputableInPolyTime.snd _ _
  have ht : ComputableInPolyTime Prod.fst e (encFinite Bool) := ComputableInPolyTime.fst _ _
  have hor : ComputableInPolyTime (originNorm Sid) encBits encBits :=
    (inCode_poly (originEnc Sid)).ite ComputableInPolyTime.id' (ComputableInPolyTime.const _)
  have hw : ComputableInPolyTime (writesNorm P target) encBits encBits :=
    ((ComputableInPolyTime.filter (inCode_poly (entryEnc P target))).comp computableInPolyTime_frames).of_enc_eq fun _ => rfl
  have htail : ComputableInPolyTime (fun x : Bool × List Bool =>
      if x.1 then writesNorm P target (dropDelimited x.2) else []) e encBits := by
    apply ComputableInPolyTime.finite_cases (tag := Prod.fst)
      (branch := fun c x => if c then writesNorm P target (dropDelimited x.2) else []) ht
    intro c
    cases c
    · exact ComputableInPolyTime.const _
    · exact hw.comp (ComputableInPolyTime.dropDelimited.comp hp)
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.delimit.comp (hor.comp (ComputableInPolyTime.undelimit.comp hp))) htail

def reply : (q : Query P Sid) → Stamped (Position Sid 2) (SetupR P) q ↪ List Bool
  | (_, .eval) => ⟨fun _ => [], fun _ _ _ => Subsingleton.elim _ _⟩
  | (_, .program _) => encBool

def decodeReply : (q : Query P Sid) → List Bool → Stamped (Position Sid 2) (SetupR P) q
  | (_, .eval), _ => ()
  | (_, .program _), w => w.headD false

def replyNorm : Bool → List Bool → List Bool
  | false, _ => []
  | true, w => encBool (w.headD false)

omit [Session Sid] in
theorem decodeReply_reply (q : Query P Sid) (r : Stamped (Position Sid 2) (SetupR P) q) :
    decodeReply q (reply q r) = r := by
  rcases q with ⟨c, _ | w⟩ <;> rfl

omit [Session Sid] in
theorem reply_decodeReply (q : Query P Sid) (w : List Bool) :
    reply q (decodeReply q w) = replyNorm (channel q) w := by
  rcases q with ⟨c, _ | b⟩ <;> rfl

theorem replyNorm_poly :
    ComputableInPolyTime (fun x : Bool × List Bool => replyNorm x.1 x.2)
      (encProd (encFinite Bool) encBits) encBits := by
  apply ComputableInPolyTime.finite_cases (tag := Prod.fst)
    (branch := fun c x => replyNorm c x.2) (ComputableInPolyTime.fst _ _)
  intro c
  cases c
  · exact ComputableInPolyTime.const _
  · have h : ComputableInPolyTime (fun w : List Bool => w.headD false) encBits encBool :=
      (ComputableInPolyTime.headD false (encA := encBool)).comp ComputableInPolyTime.bitsToList
    exact (ComputableInPolyTime.snd _ _).trans (h.of_enc_eq fun _ => rfl)

def words (P : ℕ → Params) (target : Sid) :
    DepWordInterface (fun k => Stamped (Position Sid 2) (SetupR (P k))) where
  Channel := Bool
  channel _ := channel
  request _ := request target
  decodeQuery k := decodeQuery (P k) target
  decodeQuery_request _ := decodeQuery_request target
  reply _ := reply
  decodeReply _ := decodeReply
  decodeReply_reply _ := decodeReply_reply
  replyNormalize _ := replyNorm
  reply_decodeReply _ := reply_decodeReply
  computable_replyNormalize _ := replyNorm_poly
  requestNormalize k := requestNorm (P k) target
  request_decodeQuery _ c w := ⟨channel_decodeQuery target c w, (requestNorm_eq target c w).symm⟩
  computable_requestNormalize _ := requestNorm_poly target

def card (q : Query P Sid) : ℕ :=
  match q.2 with
  | .eval => GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P
  | .program _ => 0

def lend (k : ℕ) (q : Query P Sid) : Stamped (Position Sid 2) (SetupL P Sid k) q ≃ Fin (card q) :=
  match q with
  | (_, .eval) => Equiv.refl _
  | (_, .program _) => (Equiv.equivOfIsEmpty Empty (Fin 0))

def presentation (P : ℕ → Params) (target : Sid) :
    Computational.Presentation (fun k => Stamped (Position Sid 2) (SetupL (P k) Sid k))
      (fun k => Stamped (Position Sid 2) (SetupR (P k))) where
  words := words P target
  card _ := card
  lend k q := lend (P := P k) (Sid := Sid) k q

def deployment (P : ℕ → Params) (target : Sid) : Computational.Global.Deployment 2 where
  position _ := Position Sid 2
  held _ := Quantum.ProgrammableRO.held target 2
  owner _ := Position.party
  query k := Request (Value (P := P k))
  reply k := SetupR (P k)
  lend k := SetupL (P k) Sid
  port := presentation P target

def setup (P : ℕ → Params) (target : Sid) [DecidableEq Sid]
    [∀ k, Nonempty (P k).Table] [∀ k, Nonempty (P k).Seed] :
    Computational.Global.Setup (deployment P target) :=
  fun k => nativeSetup (P k) Sid

end QromOT.BatchOT.Global.CertifiedSetupWords
