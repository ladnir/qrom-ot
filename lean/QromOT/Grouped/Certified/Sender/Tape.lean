import QromOT.Grouped.Certified.Sender.TapeAux.Code
import QromOT.Grouped.Certified.Context.Eval
import QromOT.Grouped.Certified.Reduces

/-! # X4t: the sender tape

The corrupt-sender column test of `shape k` at a fixed challenge draws eight things
(`Seeded/Foreign.lean`, table at the top): the local table, the hybrid columns, the key coins, the
foreign table, the coins of both parties, the first packet and the masks. With both tables
replaced by their polynomial seeds (`sender_poly_shape`, degrees `degree k Q` local and `2 * Q`
foreign), every draw has polynomially many bits. This file puts all of them on one tape.

* `SenderTape Sid k Q`: the eight draws (`seed`, `columns`, `coins`, `foreign`, `sender`,
  `receiver`, `first`, `masks`).
* `tape Sid k Q`: their law, the product of the exact laws in draw order (uniform seeds, columns,
  packet and masks; `samplePi (samplePi key)`, `senderCoins enc`, `receiverCoins key`). No sampler
  is involved: `Reduces.of_mixture` consumes the law and a word code.
* `tapeCode Sid k Q`, `tapeWord Sid k Q`: a fixed-width `BitCode` of the tape (the eight codes of
  `TapeAux/Code.lean` side by side, in draw order) and its word; `length_tapeWord` gives exactly
  `tapeBits Sid k Q = degree k Q * Σ_d fieldWidth k d + 2 * Q * Σ_d foreignWidth Sid k d +
  drawBits k` bits, polynomial for a polynomial budget (`tapeBits_poly`).
* `SenderTape.memory`, `SenderTape.base`, `SenderTape.table`: the initial memory of both
  parties, the foreign table and the patched, reprogrammed local table of the run, as functions
  of the tape (and of the challenge, for the table).
* `fixedTest E sid Y ρ b A a t w`: the rest of the test on tape `t` and challenge word `w`: one
  plain run `E.play (plainReal sid {0} (shape k)) (PMF.pure (t.memory b, fresh sid t.base
  (t.table b A a (challengeOf k w)))) Y ρ`. Its only randomness is the caller's own (samples and
  measurements of `Y`).
* **`sender_tape`**: `wordTest k (Switch.test (key k) (E.senderView sid (enc k) (key k) Y ρ b) A a)
  c x = (tape Sid k Q).bind fun t => fixedTest E sid Y ρ b A a t (assembleWord (k, encProd encBits
  encBits (contextWord k c, x)))` for every allowed caller with at most `Q` public evaluations.
* `sender_mixture`: the form consumed by X4f: a QPT family `M` that on input
  `encProd (encProd (tapeWord t, contextWord k (c k)), x)` has the law of `fixedTest … t
  (assembleWord …)` gives `Reduces` of the column test (`Reduces.of_mixture` with `ε = 0`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Seeded Seeded FourWay
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open Cslib.Encoding (encProd encBits encBool)
open scoped Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable (Sid : Type) [Global.Session Sid]

/-! ## The tape and its law -/

/-- **Every draw of the sender column test at a fixed challenge**, with both tables seeded:
the local seed (`degree k Q` coefficients per purpose), the hybrid columns, the key coins, the
foreign seed (`2 * Q` coefficients per purpose), the coins of both parties, the first packet
and the masks. -/
structure SenderTape (k Q : ℕ) where
  seed : Seed (polyHashes k) (degree k Q)
  columns : (shape k).A → Switch.Column (shape k)
  coins : (shape k).A → Switch.Coin (shape k)
  foreign : ForeignSeed (polyForeign Sid k) (2 * Q)
  sender : (shape k).Sender
  receiver : (shape k).Receiver
  first : (shape k).First
  masks : (shape k).Masks

/-- **The tape law**: the product of the exact laws of the eight draws, in draw order. -/
def tape (k Q : ℕ) : PMF (SenderTape Sid k Q) :=
  (𝒰 (Seed (polyHashes k) (degree k Q))).bind fun c =>
  (𝒰 ((shape k).A → Switch.Column (shape k))).bind fun x =>
  (samplePi (ι := (shape k).A) (samplePi (ι := (shape k).G) (key k))).eval.bind fun y =>
  (𝒰 (ForeignSeed (polyForeign Sid k) (2 * Q))).bind fun c' =>
  ((shape k).senderCoins (enc k)).eval.bind fun s =>
  ((shape k).receiverCoins (key k)).eval.bind fun r =>
  (𝒰 (shape k).First).bind fun f =>
  (𝒰 (shape k).Masks).bind fun u =>
  PMF.pure ⟨c, x, y, c', s, r, f, u⟩

variable {Sid}

namespace SenderTape
variable {k Q : ℕ} (t : SenderTape Sid k Q)

/-- The initial memory of the run: the receiver coins with the key of column `b` and the pads
restored from the packet and the masks (`Switch.initial`), and the sender coins. -/
def memory (b : (shape k).A) : (shape k).Memory :=
  { r := restored { t.receiver with key := t.coins b } t.first t.masks, s := t.sender }

/-- The foreign table of the run. -/
def base : Base (shape k) Sid := foreignTable (polyForeign Sid k) t.foreign

/-- The local table of the run: the seeded table with the challenge matrices written in, and the
first packet programmed on the permuted hybrid columns with column `a` replaced by the challenge
keys. -/
def table (b : (shape k).A) (A : Finset (shape k).A) (a : (shape k).A)
    (C : Switch.Challenge (shape k)) : (shape k).Table :=
  program t.first t.masks ((shape k).matrices.write (Seeded.table (polyHashes k) t.seed) C.1)
    (Switch.permute (shape k) t.receiver.choice b
      (Function.update (Switch.columns (S := shape k) C.1 A t.columns t.coins) a C.2))

end SenderTape

/-! ## The tape word -/

variable (Sid) in
/-- The fields of the tape, in draw order. -/
abbrev TapeFields (k Q : ℕ) :=
  Seed (polyHashes k) (degree k Q) × ((shape k).A → Switch.Column (shape k)) ×
    ((shape k).A → Switch.Coin (shape k)) × ForeignSeed (polyForeign Sid k) (2 * Q) ×
    (shape k).Sender × (shape k).Receiver × (shape k).First × (shape k).Masks

variable (Sid) in
/-- The tape as its tuple of fields. -/
def SenderTape.equiv (k Q : ℕ) : SenderTape Sid k Q ≃ TapeFields Sid k Q where
  toFun t := (t.seed, t.columns, t.coins, t.foreign, t.sender, t.receiver, t.first, t.masks)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1,
    p.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (Sid) in
/-- **The tape code**: the codes of the eight draws side by side, in draw order (local seed,
columns, key coins, foreign seed, sender coins, receiver coins, first packet, masks). -/
def tapeCode (k Q : ℕ) : BitCode (SenderTape Sid k Q) :=
  ((TapeCode.seedCode k (degree k Q)).prod ((TapeCode.columnsCode k).prod
    ((TapeCode.coinsCode k).prod ((TapeCode.foreignSeedCode Sid k (2 * Q)).prod
    ((TapeCode.senderCode k).prod ((TapeCode.receiverCode k).prod
    ((Wire.first k).prod (TapeCode.masksCode k)))))))).transfer (SenderTape.equiv Sid k Q)

variable (Sid) in
/-- **The tape word.** -/
def tapeWord (k Q : ℕ) (t : SenderTape Sid k Q) : List Bool :=
  word (tapeCode Sid k Q) t

variable (Sid) in
/-- The number of bits of the tape: both seeds and all other draws. -/
def tapeBits (k Q : ℕ) : ℕ :=
  degree k Q * ∑ d, fieldWidth k d + 2 * Q * ∑ d, foreignWidth Sid k d + drawBits k

theorem tapeCode_width (k Q : ℕ) : (tapeCode Sid k Q).width = tapeBits Sid k Q := by
  simp only [tapeCode, tapeBits, drawBits, BitCode.transfer_width, BitCode.prod_width,
    TapeCode.seedCode_width, TapeCode.columnsCode_width, TapeCode.coinsCode_width,
    TapeCode.foreignSeedCode_width, TapeCode.senderCode_width, TapeCode.receiverCode_width,
    TapeCode.firstCode_width, TapeCode.masksCode_width]
  ring

/-- Every tape word has exactly `tapeBits` bits. -/
@[simp] theorem length_tapeWord (k Q : ℕ) (t : SenderTape Sid k Q) :
    (tapeWord Sid k Q t).length = tapeBits Sid k Q :=
  List.length_ofFn.trans (tapeCode_width k Q)

theorem tapeWord_injective (k Q : ℕ) : Function.Injective (tapeWord Sid k Q) :=
  (word (tapeCode Sid k Q)).injective

variable (Sid) in
/-- **The tape word has polynomially many bits** for a polynomially bounded caller budget. -/
theorem tapeBits_poly {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :
    PolynomiallyBounded fun k => tapeBits Sid k (q k) :=
  ((seedBits_poly hq).add (foreignSeedBits_poly Sid hq)).add drawBits_poly

instance (k Q : ℕ) : Finite (SenderTape Sid k Q) :=
  Finite.of_injective _ (tapeCode Sid k Q).enc.injective

/-! ## The test on a fixed tape -/

variable [DecidableEq Sid] {k : ℕ} (E : (shape k).Encoding Sid) (sid : Sid)
  {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- **The test on a fixed tape** `t` and challenge word `w`: one plain real run against the
caller, from the memory, foreign table and patched local table of the tape. The caller's own
samples and measurements are its only randomness. -/
def fixedTest (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (b : (shape k).A)
    (A : Finset (shape k).A) (a : (shape k).A) {Q : ℕ} (t : SenderTape Sid k Q)
    (w : List Bool) : PMF Bool :=
  E.play (plainReal sid {0} (shape k))
    (PMF.pure (t.memory b, fresh sid t.base (t.table b A a (challengeOf k w)))) Y ρ

/-- **X4t: the sender column test is a tape mixture of fixed-tape tests.** For every allowed
caller with at most `Q` public evaluations, the word test of the corrupt-sender column test at
context `c` and sample word `x` draws a tape from `tape Sid k Q` and runs `fixedTest` on the
challenge word computed by `assembleWord` from the context word and the sample. -/
theorem sender_tape (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (ok : E.allowed sid {0} Y)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (b : (shape k).A) (A : Finset (shape k).A) (a : (shape k).A) (c : Context k) (x : List Bool) :
    wordTest k (Switch.test (key k) (E.senderView sid (enc k) (key k) Y ρ b) A a) c x =
      (tape Sid k Q).bind fun t => fixedTest E sid Y ρ b A a t
        (assembleWord (k, encProd encBits encBits (contextWord k c, x))) := by
  rw [wordTest_eq_word, ← sender_poly_shape k E sid Y ρ ok hq b A a]
  simp only [seededTest, testAt, seededView, Seeded.senderAt, Switch.mix, Switch.initial,
    Encoding.continueReal, tape, PMF.bind_bind, PMF.pure_bind]
  iterate 8 refine congrArg _ (funext fun _ => ?_)
  rfl

/-! ## The mixture form consumed by X4f -/

/-- **From a fixed-tape machine to `Reduces`.** If a QPT family `M` with advice, on the input
`encProd (encProd (tapeWord t, contextWord k (c k)), x)`, has exactly the law of the fixed-tape
test of `t` at the challenge word `assembleWord (k, encProd (contextWord k (c k), x))`, then the
column test reduces (`Reduces.of_mixture` with `ε = 0`; tape word length `tapeBits`). -/
theorem sender_mixture {W Ref : ℕ → Type} [∀ k, Wires (W k)] [∀ k, Fintype (Ref k)]
    [∀ k, DecidableEq (Ref k)] (E : ∀ k, (shape k).Encoding Sid)
    (Y : ∀ k, (E k).CallerProgram (W k) Bool) (ρ : ∀ k, Device (W k) (Ref k))
    (ok : ∀ k, (E k).allowed sid {0} (Y k)) {q : ℕ → ℕ} (hq : PolynomiallyBounded q)
    (cost : ∀ k, OracleComp.IsCostBounded ((E k).count (W k)) (Y k) (q k))
    (b : ∀ k, (shape k).A) (A : ∀ k, Finset (shape k).A) (a : ∀ k, (shape k).A)
    (c : ∀ k, Context k) (adv : QuantumAdvice) (M : ℕ → List Bool → Game)
    (hM : IsQPTWithAdvice adv encBool M)
    (run : ∀ k (t : SenderTape Sid k (q k)) (x : List Bool),
      M k (encProd encBits encBits (encProd encBits encBits
        (tapeWord Sid k (q k) t, contextWord k (c k)), x)) =
      fixedTest (E k) sid (Y k) (ρ k) (b k) (A k) (a k) t
        (assembleWord (k, encProd encBits encBits (contextWord k (c k), x)))) :
    Reduces fun k => wordTest k
      (Switch.test (key k) ((E k).senderView sid (enc k) (key k) (Y k) (ρ k) (b k)) (A k) (a k))
      (c k) := by
  refine Reduces.of_mixture (fun k => tape Sid k (q k)) (fun k => tapeWord Sid k (q k))
    (tapeBits_poly Sid hq) (fun k t => (length_tapeWord k (q k) t).le) adv M hM
    (fun k => contextWord k (c k)) (contextWord_polynomial c) 0 negligible_zero fun k x => ?_
  rw [sender_tape (E k) sid (Y k) (ρ k) (ok k) (cost k) (b k) (A k) (a k) (c k) x]
  simp only [run, Game.advantage_self, Pi.zero_apply, le_refl]

end QromOT.BatchOT.Grouped.Lattice.Certified
