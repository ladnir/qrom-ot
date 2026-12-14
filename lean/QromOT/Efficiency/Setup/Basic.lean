import QromOT.Global.Authenticated.Layout
import CslibFrontier.Crypto.Protocols.UC.Quantum.ComputationalGlobal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-! # Authenticated setup word format -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedSetupWords

open Cslib Cslib.Encoding Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.Quantum (BitCode)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position Writes)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (Request)
open QromOT.BatchOTq AuthenticatedLayout

variable {P : Params} {Sid : Type} [Session Sid]

/-- Turn a finite wire word into its bit list, in the same wire order. -/
def wireWord (n : ℕ) : (Fin n → Bool) ↪ List Bool where
  toFun := List.ofFn
  inj' := List.ofFn_injective

@[simp] theorem length_wireWord {n : ℕ} (w : Fin n → Bool) : (wireWord n w).length = n :=
  List.length_ofFn

/-- The controller tag identifies the caller and, for a component, the party.
Only component origins have a session field. -/
def OriginData (i : Fin 5) (Sid : Type) : Type :=
  if i.val < 2 then Unit else Sid

def originEquiv (Sid : Type) : Caller (Position Sid 2) ≃ (Σ i : Fin 5, OriginData i Sid) where
  toFun
    | .environment => ⟨0, ()⟩
    | .adversary => ⟨1, ()⟩
    | .component ⟨s, none⟩ => ⟨2, s⟩
    | .component ⟨s, some i⟩ =>
      if i = 0 then ⟨3, s⟩ else ⟨4, s⟩
  invFun
    | ⟨⟨0, _⟩, _⟩ => .environment
    | ⟨⟨1, _⟩, _⟩ => .adversary
    | ⟨⟨2, _⟩, u⟩ => .component ⟨u, none⟩
    | ⟨⟨3, _⟩, u⟩ => .component ⟨u, some 0⟩
    | ⟨⟨4, _⟩, u⟩ => .component ⟨u, some 1⟩
    | ⟨⟨k + 5, h⟩, _⟩ => (by omega : False).elim
  left_inv x := by
    cases x with
    | environment | adversary => rfl
    | component p =>
      obtain ⟨s, _ | i⟩ := p
      · rfl
      · fin_cases i <;> rfl
  right_inv x := by
    obtain ⟨i,u⟩ := x
    fin_cases i
    · cases u
      rfl
    · cases u
      rfl
    · rfl
    · rfl
    · rfl

def originPayload (i : Fin 5) : BitCode (OriginData i Sid) :=
  if h : i.val < 2 then
    (show Unit = OriginData i Sid by simp [OriginData, h]) ▸ BitCode.unit
  else
    (show Sid = OriginData i Sid by simp [OriginData, h]) ▸ Session.wire

def originCode (Sid : Type) [Session Sid] : BitCode (Caller (Position Sid 2)) :=
  (BitCode.tagged originPayload).transfer (originEquiv Sid)

def originEnc (Sid : Type) [Session Sid] : Caller (Position Sid 2) ↪ List Bool :=
  (originCode Sid).enc.trans (wireWord _)

def originDecode (Sid : Type) [Session Sid] (w : List Bool) : Caller (Position Sid 2) :=
  (Function.partialInv (originEnc Sid) w).getD .adversary

@[simp] theorem originDecode_enc (c : Caller (Position Sid 2)) :
    originDecode Sid (originEnc Sid c) = c := by
  simp [originDecode, Function.partialInv_left (originEnc Sid).injective]

open SessionRouting (Word)

/-- An entry carries the existing typed address and answer encodings. The fixed
session in its address is a format constant. Programming authority and the
actual session are determined by the separately authenticated origin. -/
def entryBits (P : Params) (target : Sid) : (Σ x : Key P, Value x) ↪
    Word (GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P) where
  toFun := fun ⟨x,v⟩ => Fin.append (encodeAddress target x) (encodeAnswer (Sid := Sid) x v)
  inj' := by
    rintro ⟨x,v⟩ ⟨y,w⟩ h
    have hk := congrArg (fun a => decodeAddress (P := P) (Sid := Sid) (BitCode.leftBits a)) h
    simp only [BitCode.leftBits_append, decodeAddress_encode, Option.some.injEq, Prod.mk.injEq, true_and] at hk
    subst y
    have hv := congrArg BitCode.rightBits h
    simp only [BitCode.rightBits_append] at hv
    rw [(encodeAnswer (Sid := Sid) x).injective hv]

def entryEnc (P : Params) (target : Sid) : (Σ x : Key P, Value x) ↪ List Bool :=
  (entryBits P target).trans (wireWord _)

def entryDecode (P : Params) (target : Sid) : List Bool → Option (Σ x : Key P, Value x) :=
  Function.partialInv (entryEnc P target)

@[simp] theorem entryDecode_enc (target : Sid) (x : Σ x : Key P, Value x) :
    entryDecode P target (entryEnc P target x) = some x :=
  Function.partialInv_left (entryEnc P target).injective x

/-- A batch is the framed list of its entries. Order and multiplicity are
preserved, including repeated keys. On malformed input discard invalid entries. -/
def writesDecode (P : Params) (target : Sid) (w : List Bool) : Writes (Value (P := P)) :=
  (frames w).filterMap (entryDecode P target)

@[simp] theorem writesDecode_enc (target : Sid) (xs : Writes (Value (P := P))) :
    writesDecode P target (encList (entryEnc P target) xs) = xs := by
  rw [writesDecode, frames_encList]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

abbrev Query (P : Params) (Sid : Type) := Caller (Position Sid 2) × Request (Value (P := P))

/-- The channel bit is false for a coherent evaluation and true for a write. -/
def channel : Query P Sid → Bool
  | (_, .eval) => false
  | (_, .program _) => true

def request (target : Sid) : Query P Sid → List Bool
  | (c, .eval) => delimit (originEnc Sid c)
  | (c, .program w) => delimit (originEnc Sid c) ++ encList (entryEnc P target) w

def decodeQuery (P : Params) (target : Sid) (c : Bool) (w : List Bool) : Query P Sid :=
  (originDecode Sid (undelimit w),
    if c then .program (writesDecode P target (dropDelimited w)) else .eval)

@[simp] theorem decodeQuery_request (target : Sid) (q : Query P Sid) :
    decodeQuery P target (channel q) (request target q) = q := by
  rcases q with ⟨c, q⟩
  cases q <;> simp [decodeQuery, channel, request]

@[simp] theorem channel_decodeQuery (target : Sid) (c : Bool) (w : List Bool) :
    channel (decodeQuery P target c w) = c := by
  cases c <;> rfl

def writeCount (q : Query P Sid) : ℕ :=
  match q.2 with
  | .eval => 0
  | .program w => w.length

theorem length_entryEnc (target : Sid) (e : Σ x : Key P, Value x) :
    (entryEnc P target e).length = GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P :=
  length_wireWord _

theorem writeCount_le_length (target : Sid) (q : Query P Sid) :
    writeCount q ≤ (request target q).length := by
  rcases q with ⟨c, q⟩
  cases q with
  | eval => exact Nat.zero_le _
  | program w =>
    simp only [writeCount, request, List.length_append,
      length_encList_of_forall (entryEnc P target) w (fun x _ => length_entryEnc target x)]
    calc
      w.length = w.length * 1 := (Nat.mul_one _).symm
      _ ≤ w.length * (2 * (GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.le_add_left _ _

end QromOT.BatchOT.Global.CertifiedSetupWords
