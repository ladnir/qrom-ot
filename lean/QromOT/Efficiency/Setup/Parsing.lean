import QromOT.Efficiency.Setup.Deployment

/-! # Structural setup parsing and charge bounds -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedSetupWords

open Cslib Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited length_delimit)
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.GlobalPort
open Cslib.Crypto.Protocols.UC.Quantum (BitCode)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open QromOT.BatchOTq AuthenticatedLayout SessionRouting

variable {P : Params} {Sid : Type} [Session Sid]

theorem length_request_eval (target : Sid) (c : Caller (Position Sid 2)) :
    (request (P := P) target (c,.eval)).length = 2 * (originCode Sid).width + 1 := by
  simp only [request, length_delimit, originEnc, Function.Embedding.trans_apply, length_wireWord]

theorem length_request_program (target : Sid) (c : Caller (Position Sid 2))
    (w : Cslib.Crypto.Protocols.UC.ProgrammableRO.Writes (Value (P := P))) :
    (request target (c,.program w)).length =
      2 * (originCode Sid).width + 1 +
        w.length * (2 * (GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P) + 1) := by
  simp only [request, List.length_append, length_delimit, originEnc,
    Function.Embedding.trans_apply, length_wireWord,
    length_encList_of_forall (entryEnc P target) w (fun x _ => length_entryEnc target x)]

private theorem frames_count (w : List Bool) : (frames w).length ≤ w.length := by
  induction w using frames.induct with
  | case1 => simp
  | case2 w hw ih =>
    rw [frames_of_ne_nil hw, List.length_cons]
    exact (Nat.succ_le_succ ih).trans (length_dropDelimited_lt hw)

theorem writeCount_decode_le_length (target : Sid) (c : Bool) (w : List Bool) :
    writeCount (decodeQuery P target c w) ≤ w.length := by
  cases c with
  | false => exact Nat.zero_le _
  | true =>
    change ((frames (dropDelimited w)).filterMap (entryDecode P target)).length ≤ w.length
    exact (List.length_filterMap_le _ _).trans ((frames_count _).trans (length_dropDelimited_le _))

/-- Read a list on a fixed-width register. A missing bit is zero. The caller
checks canonical encoding after parsing, so an invalid frame cannot alias
a valid entry. -/
def getWord (n : ℕ) (w : List Bool) : Word n :=
  fun i => w[i.val]?.getD false

@[simp] theorem getWord_wireWord {n : ℕ} (v : Word n) : getWord n (wireWord n v) = v := by
  funext i
  simp [getWord, wireWord, i.isLt]

/-- The origin is parsed using its structural tag and the configured SID code.
The default is the ordinary adversary origin. -/
def readOrigin (Sid : Type) [Session Sid] (w : List Bool) : Caller (Position Sid 2) :=
  if w.length = (originCode Sid).width then
    ((originCode Sid).dec (getWord _ w)).getD .adversary
  else .adversary

private theorem wireWord_getWord {n : ℕ} {w : List Bool} (h : w.length = n) :
    wireWord n (getWord n w) = w := by
  apply List.ext_getElem
  · simpa using h.symm
  · intro i hi hj
    simp [wireWord, getWord, hj]

theorem readOrigin_eq (w : List Bool) : readOrigin Sid w = originDecode Sid w := by
  classical
  by_cases h : ∃ c, originEnc Sid c = w
  · obtain ⟨c,rfl⟩ := h
    rw [originDecode_enc]
    simp only [readOrigin, originEnc, Function.Embedding.trans_apply,
      length_wireWord, ite_true, getWord_wireWord, (originCode Sid).dec_enc, Option.getD_some]
  · have hn : Function.partialInv (originEnc Sid) w = none := by
      cases e : Function.partialInv (originEnc Sid) w with
      | none => rfl
      | some c => exact False.elim (h ⟨c,partialInv_some _ _ _ e⟩)
    simp only [originDecode, hn, Option.getD_none, readOrigin]
    split
    next hw =>
      cases e : (originCode Sid).dec (getWord _ w) with
      | none => rfl
      | some c =>
        exact False.elim (h ⟨c, by
          unfold originEnc
          rw [Function.Embedding.trans_apply, (originCode Sid).enc_dec _ _ e,
            wireWord_getWord hw]⟩)
    next => rfl

def nativeWord (x : Key P) (v : Value x) : Word (x.1.outputBits P) :=
  match x with
  | ⟨.main, a⟩ => Compact.mainEnc P a v
  | ⟨.bind, _⟩ => bitVecEquiv P.wb v
  | ⟨.first, _⟩ => bitVecEquiv P.wb v
  | ⟨.challenge, _⟩ => code P.Seed v

def projectAnswer (x : Key P) (z : Word (GlobalLayout.answerBits P)) : Word (x.1.outputBits P) :=
  fun i => z ((GlobalLayout.layout P Sid).wires x.1 (Fin.castAdd _ i))

@[simp] theorem projectAnswer_encode (x : Key P) (v : Value x) :
    projectAnswer (Sid := Sid) x (encodeAnswer (Sid := Sid) x v) = nativeWord x v := by
  have he : encodeAnswer (Sid := Sid) x v = GlobalLayout.pad (Sid := Sid) x.1 (nativeWord x v) := by
    rcases x with ⟨g,x⟩
    cases g <;> rfl
  rw [he]
  funext i
  simp [projectAnswer, GlobalLayout.pad]

abbrev MainReader (P : Params) := (a : P.Addr) → Word P.w → Option (P.Val a)

def readValue (main : MainReader P) : (x : Key P) → Word (x.1.outputBits P) → Option (Value x)
  | ⟨.main, a⟩, v => main a v
  | ⟨.bind, _⟩, v => some ((bitVecEquiv P.wb).symm v)
  | ⟨.first, _⟩, v => some ((bitVecEquiv P.wb).symm v)
  | ⟨.challenge, _⟩, v => decode P.Seed v

theorem readValue_encode (main : MainReader P)
    (left : ∀ a v, main a (Compact.mainEnc P a v) = some v)
    (x : Key P) (v : Value x) : readValue main x (nativeWord x v) = some v := by
  rcases x with ⟨g,x⟩
  cases g <;> simp [readValue, nativeWord, left]

/-- Parse the two native words, then check the exact canonical encoding.
The check rejects a foreign format SID, nonzero padding and incomplete words. -/
def readEntry (main : MainReader P) (target : Sid) (w : List Bool) : Option (Σ x : Key P, Value x) := do
  let z := getWord (GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P) w
  let (_,x) ← decodeAddress (BitCode.leftBits z)
  let v ← readValue main x (projectAnswer (Sid := Sid) x (BitCode.rightBits z))
  let r : Σ x : Key P, Value x := ⟨x,v⟩
  if entryEnc P target r = w then some r else none

theorem readEntry_encode (main : MainReader P)
    (left : ∀ a v, main a (Compact.mainEnc P a v) = some v)
    (target : Sid) (r : Σ x : Key P, Value x) :
    readEntry main target (entryEnc P target r) = some r := by
  obtain ⟨x,v⟩ := r
  have h : getWord _ (entryEnc P target ⟨x,v⟩) =
      Fin.append (encodeAddress target x) (encodeAnswer (Sid := Sid) x v) :=
    getWord_wireWord _
  simp [readEntry, h, readValue_encode main left]

theorem readEntry_eq (main : MainReader P)
    (left : ∀ a v, main a (Compact.mainEnc P a v) = some v)
    (target : Sid) (w : List Bool) : readEntry main target w = entryDecode P target w := by
  classical
  by_cases h : ∃ r, entryEnc P target r = w
  · obtain ⟨r,rfl⟩ := h
    rw [readEntry_encode main left, entryDecode_enc]
  · have hn : Function.partialInv (entryEnc P target) w = none := by
      cases e : Function.partialInv (entryEnc P target) w with
      | none => rfl
      | some r => exact False.elim (h ⟨r,partialInv_some _ _ _ e⟩)
    rw [entryDecode, hn]
    unfold readEntry
    let z := getWord (GlobalLayout.addressBits P Sid + GlobalLayout.answerBits P) w
    change (_ : Option (Σ x : Key P, Value x)) = none
    cases hd : decodeAddress (P := P) (Sid := Sid) (BitCode.leftBits z) with
    | none => simp [z] at hd; simp [hd]
    | some p =>
      obtain ⟨s,x⟩ := p
      cases hv : readValue main x (projectAnswer (Sid := Sid) x (BitCode.rightBits z)) with
      | none => simp [z] at hd hv; simp [hd,hv]
      | some v => simp [z] at hd hv; simp [hd,hv, show entryEnc P target ⟨x,v⟩ ≠ w from fun e => h ⟨_,e⟩]

end QromOT.BatchOT.Global.CertifiedSetupWords
