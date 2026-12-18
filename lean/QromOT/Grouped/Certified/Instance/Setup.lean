import QromOT.Grouped.Certified.Instance.SetupAux.Entry

/-! # W3: setup-port word presentation

`setupPort : SetupPort encoding` presents the stamped grouped setup port
`Stamped (Position Sid 2) (Request (shape k).Value)` with the format of the binary
`CertifiedSetupWords` (generic version in `SetupAux/Words.lean`):

* channel `false`, an evaluation: the framed authenticated origin word `originEnc Sid c`;
* channel `true`, a programming batch: the framed origin word, then the framed entry words;
* replies: empty for an evaluation, one bit for a batch;
* lending: an evaluation lends the gate `address.width + width` wires in order, a batch none.

A programming entry `(x, v)` carries no session (the programming session is the one of the
authenticated origin, `ProgrammableRO.program`). Its word `setupEntry k (x, v)` is the address
word of `x` in the unit format session (`formatSession`, a zero-width session code) followed by
the answer word `answer x v` of `encoding`, i.e. `tagWord ++ input code ++ zeros ++ answer word`.
It equals `Wire.entryOf (encoding k) ()` at `Sid := Unit` (`setupEntry_eq_entryOf`); its uniform
validator is `setupEntry_valid` (both in `SetupAux/Entry.lean`).

Main results: `setup_norm`, `setup_card`, `setup_cardCost`, and the reply caps `setup_reply_le`
(one bit), `setup_replyCap` (a polynomial), `setup_replyBound` (a polynomially bounded function).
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
open Turing.MultiTapeTM DepWordInterface
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

/-- **The setup-port presentation** of the concrete four-way encoding. -/
def setupPort : SetupPort (encoding (Sid := Sid)) :=
  SetupWords.presentation setupEntry setupEntry_valid
    (fun k => (encoding (Sid := Sid) k).address.width) (fun k => (encoding (Sid := Sid) k).width)

omit [DecidableEq Sid]

theorem setup_norm : (setupPort (Sid := Sid)).words.UniformNormalization :=
  SetupWords.uniformNormalization setupEntry setupEntry_valid

theorem setup_card : HasLendCard 2 (setupPort (Sid := Sid)).words (setupPort (Sid := Sid)).card :=
  SetupWords.hasLendCard setupEntry setupEntry_valid _ _ encoding_gate_ppt

theorem setup_cardCost : ComputableInPolyTime
    (fun x : PPTParam 2 × ((setupPort (Sid := Sid)).words.Channel × List Bool) =>
      (setupPort (Sid := Sid)).card x.1.secParam
        ((setupPort (Sid := Sid)).words.decodeQuery x.1.secParam x.2.1 x.2.2))
    (encProd (encPPTParam 2) (encProd (encFinite (setupPort (Sid := Sid)).words.Channel) encBits))
    encUnary :=
  setup_card

/-- Setup replies are at most one bit. -/
theorem setup_reply_le (k : ℕ) (q) (r) : ((setupPort (Sid := Sid)).words.reply k q r).length ≤ 1 :=
  SetupWords.length_reply_le (V := fun k => (shape k).Value) (Sid := Sid) (k := k) q r

/-- A polynomial reply cap (for `fitsP`). -/
theorem setup_replyCap : ∃ cap : Polynomial ℕ,
    ∀ k q r, ((setupPort (Sid := Sid)).words.reply k q r).length ≤ cap.eval k :=
  ⟨1, fun k q r => by simpa using setup_reply_le k q r⟩

/-- A polynomially bounded reply cap (for `fits`, `fitsI`). -/
theorem setup_replyBound : ∃ cap : ℕ → ℕ, PolynomiallyBounded cap ∧
    ∀ k q r, ((setupPort (Sid := Sid)).words.reply k q r).length ≤ cap k :=
  ⟨fun _ => 1, PolynomiallyBounded.const 1, fun k q r => setup_reply_le k q r⟩

/-! ### The request words -/

open Cslib.Encoding (delimit) in
theorem setupPort_request_eval (k : ℕ) (c : Cslib.Crypto.Protocols.UC.GlobalPort.Caller (Cslib.Crypto.Protocols.UC.ProgrammableRO.Position Sid 2)) :
    (setupPort (Sid := Sid)).words.request k (c, .eval) =
      delimit (Global.CertifiedSetupWords.originEnc Sid c) := rfl

open Cslib.Encoding (delimit) in
theorem setupPort_request_program (k : ℕ) (c : Cslib.Crypto.Protocols.UC.GlobalPort.Caller (Cslib.Crypto.Protocols.UC.ProgrammableRO.Position Sid 2))
    (w : Cslib.Crypto.Protocols.UC.ProgrammableRO.Writes (shape k).Value) :
    (setupPort (Sid := Sid)).words.request k (c, .program w) =
      delimit (Global.CertifiedSetupWords.originEnc Sid c) ++ encList (setupEntry k) w := rfl

theorem setupPort_channel (k : ℕ) (q) :
    (setupPort (Sid := Sid)).words.channel k q = SetupWords.channel (V := fun k => (shape k).Value) (Sid := Sid) (k := k) q := rfl

theorem setupPort_card_eval (k : ℕ) (c : Cslib.Crypto.Protocols.UC.GlobalPort.Caller (Cslib.Crypto.Protocols.UC.ProgrammableRO.Position Sid 2)) :
    (setupPort (Sid := Sid)).card k (c, .eval) =
      (encoding (Sid := Sid) k).address.width + (encoding (Sid := Sid) k).width := rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay