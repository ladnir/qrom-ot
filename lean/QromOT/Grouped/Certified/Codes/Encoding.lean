import QromOT.Grouped.Certified.Family
import QromOT.Grouped.Certified.Codes.AnswerEntry

/-! # W2: the concrete four-way oracle encoding

`encoding k : (shape k).Encoding Sid` (namespace `QromOT.BatchOT.Grouped.Lattice.FourWay`):

* `address := addressCode Sid k`: the session code `Session.wire`, the purpose tag in
  `tagWidth 12 = 4` bits, the purpose's input code `inputCode k d`, zeros up to the widest input
  code (`Codes/Address.lean`, `Codes/AddressInput.lean`);
* `width := answerSize k`;
* `answer x v := padBits (answerSize k) ((answerCode k x.1).enc v)` (`Codes/Answer.lean`);
* `decode x y := (readAnswer k x y).getD (answerDefault k x)`: the prefix read of the answer
  register, total on every word (the answer codes are full, so `readAnswer` is always `some`).

Facts for the later packages (setup port W3, compiler X1), all stated about `encoding`:

| Fact | Statement |
|---|---|
| `encoding_address`, `encoding_width`, `encoding_answer` | the three fields, by `rfl` |
| `encoding_addressWidth_ppt`, `encoding_width_ppt`, `encoding_gate_ppt` | the address width, the answer width, and their sum (the public gate width) are unary polynomial time |
| `encoding_addressWidth_poly`, `encoding_width_poly` | polynomially bounded |
| `encoding_address_word` | the address word layout |
| `encoding_address_valid` | uniform validator of address words (`HasValidation`) |
| `encoding_address_dec` | the decoder returns `some` exactly on code words (invalid words decode to `none`) |
| `encoding_addressOf_ppt`, `encoding_addressOf` | encoding: from the input's code word to the address word, polynomial time |
| `encoding_inputPart`, `encoding_sidPart`, `encoding_tagPart` (with `inputPart_ppt`, `sidPart_ppt`, `tagPart_ppt`) | decoding: projections of an address word, polynomial time |
| `encoding_answer_injective`, `encoding_invFun_answer` | `Function.invFun (E.answer x)` is a left inverse |
| `encoding_decode`, `readAnswer_eq_decode`, `encoding_decode_word`, `encoding_decode_ppt` | the decoder `E.decode` (used by `E.read`) is the prefix read on every word, polynomial time by purpose |
| `encoding_readAnswer`, `encoding_answer_word`, `encoding_answerPart` (with `answerPart_ppt`) | the left inverse is the polynomial-time prefix read of the answer word |
| `answerWidth`, `answerValidity`, `inputWidth`, `inputValidity` | per purpose, uniform widths and validators of the answer and input codes |
| `encoding_entryValid` | uniform validator of programmed-entry words `address ++ answer` for a fixed target session |
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-- Every word decodes under an answer code (the codes are full). -/
theorem answerCode_dec_isSome (k : ℕ) (d : Purpose) (w : Fin (answerCode k d).width → Bool) :
    ((answerCode k d).dec w).isSome := by
  obtain ⟨v, rfl⟩ := answer_full k d w
  rw [BitCode.dec_enc]
  rfl

/-- The answer read from an arbitrary answer register is always defined. -/
theorem readAnswer_isSome (k : ℕ) (x : (shape k).Address) (y : Fin (answerSize k) → Bool) :
    (readAnswer k x y).isSome :=
  answerCode_dec_isSome k x.1 _

/-- A fixed default answer: the value of the all-zero code word. -/
def answerDefault (k : ℕ) (x : (shape k).Address) : (shape k).Value x :=
  ((answerCode k x.1).dec fun _ => false).get (answerCode_dec_isSome k x.1 _)

def encoding (k : ℕ) : (shape k).Encoding Sid where
  address := addressCode Sid k
  width := answerSize k
  answer := answerEmb k
  decode x y := (readAnswer k x y).getD (answerDefault k x)
  decode_answer x v := by
    change (readAnswer k x (answerEmb k x v)).getD _ = v
    rw [readAnswer_answerEmb]
    rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay

namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing Turing.MultiTapeTM FS.Asym
open Global.CertifiedPartyUniform Global.CertifiedNetworkPorts

variable {Sid : Type} [Global.Session Sid]

theorem encoding_address (k : ℕ) : (encoding (Sid := Sid) k).address = addressCode Sid k := rfl
theorem encoding_width (k : ℕ) : (encoding (Sid := Sid) k).width = answerSize k := rfl
theorem encoding_answer (k : ℕ) : (encoding (Sid := Sid) k).answer = answerEmb k := rfl

/-! ### Widths -/

theorem encoding_addressWidth_ppt :
    ComputableInPolyTime (fun k => (encoding (Sid := Sid) k).address.width) encUnary encUnary :=
  addressWidth_ppt Sid

theorem encoding_width_ppt :
    ComputableInPolyTime (fun k => (encoding (Sid := Sid) k).width) encUnary encUnary :=
  answerSize_ppt

/-- The public gate width `address.width + width` (the lending card of an evaluation). -/
theorem encoding_gate_ppt :
    ComputableInPolyTime (fun k => (encoding (Sid := Sid) k).address.width +
      (encoding (Sid := Sid) k).width) encUnary encUnary :=
  ComputableInPolyTime.unary_add' encoding_addressWidth_ppt encoding_width_ppt

theorem encoding_addressWidth_poly :
    PolynomiallyBounded (fun k => (encoding (Sid := Sid) k).address.width) :=
  ppt_bound encoding_addressWidth_ppt

theorem encoding_width_poly : PolynomiallyBounded (fun k => (encoding (Sid := Sid) k).width) :=
  ppt_bound encoding_width_ppt

/-! ### Addresses -/

theorem encoding_address_word (k : ℕ) (s : Sid) (d : Purpose) (x : (shape k).Input d) :
    word (encoding (Sid := Sid) k).address (s, ⟨d, x⟩) =
      word Global.Session.wire s ++ tagWord (purposeIndex d) ++ word (inputCode k d) x ++
        List.replicate (inputMax k - (inputCode k d).width) false :=
  address_word k s d x

/-- Uniform validation of address words: a word is accepted iff it codes an address. -/
theorem encoding_address_valid : HasValidation (fun k => (encoding (Sid := Sid) k).address) :=
  addressValidity Sid

/-- Invalid words decode to `none`; the decoder inverts the code on its range. -/
theorem encoding_address_dec (k : ℕ) (b : Fin (encoding (Sid := Sid) k).address.width → Bool)
    (p : Sid × (shape k).Address) :
    (encoding (Sid := Sid) k).address.dec b = some p ↔ (encoding (Sid := Sid) k).address.enc p = b :=
  BitCode.dec_eq_some_iff _ b p

theorem encoding_addressOf (k : ℕ) (s : Sid) (d : Purpose) (x : (shape k).Input d) :
    addressOf s d (k, word (inputCode k d) x) = word (encoding (Sid := Sid) k).address (s, ⟨d, x⟩) :=
  addressOf_word s d k x

/-- Encoding an address from its input's code word is polynomial time. -/
theorem encoding_addressOf_ppt (s : Sid) (d : Purpose) :
    ComputableInPolyTime (addressOf s d) encSizedWord encBits :=
  addressOf_ppt s d

theorem encoding_sidPart (k : ℕ) (s : Sid) (d : Purpose) (x : (shape k).Input d) :
    sidPart Sid (word (encoding (Sid := Sid) k).address (s, ⟨d, x⟩)) = word Global.Session.wire s :=
  sidPart_word k s d x

theorem encoding_tagPart (k : ℕ) (s : Sid) (d : Purpose) (x : (shape k).Input d) :
    tagPart Sid (word (encoding (Sid := Sid) k).address (s, ⟨d, x⟩)) = tagWord (purposeIndex d) :=
  tagPart_word k s d x

theorem encoding_inputPart (k : ℕ) (s : Sid) (d : Purpose) (x : (shape k).Input d) :
    inputPart Sid d (k, word (encoding (Sid := Sid) k).address (s, ⟨d, x⟩)) =
      word (inputCode k d) x :=
  inputPart_word k s d x

/-! ### Answers -/

theorem encoding_answer_injective (k : ℕ) (x : (shape k).Address) :
    Function.Injective ((encoding (Sid := Sid) k).answer x) :=
  ((encoding (Sid := Sid) k).answer x).injective

/-- The read in `E.read` returns the stored value. -/
theorem encoding_invFun_answer (k : ℕ) (x : (shape k).Address) (v : (shape k).Value x) :
    Function.invFun ((encoding (Sid := Sid) k).answer x) ((encoding (Sid := Sid) k).answer x v) = v :=
  invFun_answerEmb k x v

theorem encoding_readAnswer (k : ℕ) (x : (shape k).Address) (v : (shape k).Value x) :
    readAnswer k x ((encoding (Sid := Sid) k).answer x v) = some v :=
  readAnswer_answerEmb k x v

theorem encoding_answer_word (k : ℕ) (d : Purpose) (x : (shape k).Input d)
    (v : (shape k).Answer d) :
    List.ofFn ((encoding (Sid := Sid) k).answer ⟨d, x⟩ v) =
      word (answerCode k d) v ++ List.replicate (answerSize k - (answerCode k d).width) false :=
  answer_word k d x v

/-- The left inverse as a word program: the answer's code word is a prefix of the answer word. -/
theorem encoding_answerPart (k : ℕ) (d : Purpose) (x : (shape k).Input d)
    (v : (shape k).Answer d) :
    answerPart d (k, List.ofFn ((encoding (Sid := Sid) k).answer ⟨d, x⟩ v)) =
      word (answerCode k d) v :=
  answerPart_word k d x v

/-! ### The answer decoder (`E.decode`, used by `E.read`) -/

theorem encoding_decode (k : ℕ) (x : (shape k).Address) (y : Fin (answerSize k) → Bool) :
    (encoding (Sid := Sid) k).decode x y = (readAnswer k x y).getD (answerDefault k x) := rfl

/-- On every word, `readAnswer` is defined and equals the decoder. -/
theorem readAnswer_eq_decode (k : ℕ) (x : (shape k).Address) (y : Fin (answerSize k) → Bool) :
    readAnswer k x y = some ((encoding (Sid := Sid) k).decode x y) := by
  rw [encoding_decode]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (readAnswer_isSome k x y)
  rw [hv]
  rfl

theorem ofFn_unpadBits {W w : ℕ} (hw : w ≤ W) (z : Fin W → Bool) :
    List.ofFn (BitCode.unpadBits w hw z) = (List.ofFn z).take w := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_take]
    omega
  · intro i h1 h2
    simp [BitCode.unpadBits]

/-- **The decoder as a word program**: the code word of the decoded value is the prefix of the
answer word (the answer codes are full, so validation always succeeds). -/
theorem encoding_decode_word (k : ℕ) (d : Purpose) (x : (shape k).Input d)
    (y : Fin (answerSize k) → Bool) :
    word (answerCode k d) ((encoding (Sid := Sid) k).decode ⟨d, x⟩ y) =
      answerPart d (k, List.ofFn y) := by
  have h := readAnswer_eq_decode (Sid := Sid) k ⟨d, x⟩ y
  have he := (answerCode k d).enc_dec _ _ h
  change List.ofFn ((answerCode k d).enc _) = _
  rw [he, answerPart, ofFn_unpadBits]

/-- **The decoder is polynomial time**, by purpose: on the word of any answer register it
returns the code word of the decoded value. -/
theorem encoding_decode_ppt (d : Purpose) :
    ∃ f : SizedWord → List Bool, ComputableInPolyTime f encSizedWord encBits ∧
      ∀ k (x : (shape k).Input d) (y : Fin (encoding (Sid := Sid) k).width → Bool),
        f (k, List.ofFn y) = word (answerCode k d) ((encoding (Sid := Sid) k).decode ⟨d, x⟩ y) :=
  ⟨answerPart d, answerPart_ppt d, fun k x y => (encoding_decode_word k d x y).symm⟩

/-! ### Programmed entries -/

theorem encoding_entryWord (k : ℕ) (s : Sid) (r : Σ x : (shape k).Address, (shape k).Value x) :
    entryWord Sid k s r = List.ofFn (Fin.append ((encoding (Sid := Sid) k).address.enc (s, r.1))
      ((encoding (Sid := Sid) k).answer r.1 r.2)) :=
  entryWord_eq k s r

/-- Uniform validation of the entry words of programming requests for the target `s`. -/
theorem encoding_entryValid (s : Sid) :
    ComputableInPolyTime (fun p : SizedWord =>
      Global.CertifiedSetupWords.inCode (entryWord Sid p.1 s) p.2) encSizedWord encBool :=
  entryValid s

end QromOT.BatchOT.Grouped.Lattice.FourWay
