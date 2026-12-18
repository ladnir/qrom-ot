import QromOT.Grouped.Certified.Sender.Tape
import QromOT.Grouped.Certified.Seeded.HonestForeign

/-! # X5t: the honest tape

The both-honest column test `honestTest k E sid Y ρ fake` at a fixed challenge draws the same
eight things as the corrupt-sender column test, with the same types and laws, in the same order
(`Seeded/HonestForeign.lean`, table at the top): the local table, the hybrid columns, the key
coins, the foreign table, the coins of both parties, the first packet and the masks. With both
tables seeded (`honest_poly_shape`), the tape of X4t (`Sender/Tape.lean`) carries all of them.

* `HonestTape Sid k Q`: the tape, the sender tape `SenderTape Sid k Q` of X4t. Its law is
  `tape Sid k Q`, its word `tapeWord Sid k Q` with exactly `tapeBits Sid k Q` bits
  (`length_tapeWord`, polynomial by `tapeBits_poly`).
* `HonestTape.honestTable t C`: the patched, reprogrammed local table of the run, the sender
  table `t.table a₀ ∅ a₀ C` at the honest slot `a₀ = (shape k).bits.symm 0` with no hybrid
  column (`A = ∅`).
* `fixedHonest E sid Y ρ fake t w`: the rest of the test on tape `t` and challenge word `w`: one
  book execution `PublicRun.observeBook sid E Y ρ t.base t.sender t.receiver.choice
  t.receiver.matrix fake (t.honestTable (challengeOf k w)) t.first`. Its only randomness is the
  caller's own (samples and measurements of `Y`).
* **`honest_tape`**: `wordTest k (honestTest k E sid Y ρ fake) c x = (tape Sid k Q).bind fun t =>
  fixedHonest E sid Y ρ fake t (assembleWord (k, encProd encBits encBits (contextWord k c, x)))`
  for every caller with at most `Q` public evaluations (no `E.allowed` hypothesis).
* `honest_mixture`: the form consumed by X5f: a QPT family `M` that on input
  `encProd (encProd (tapeWord t, contextWord k (c k)), x)` has the law of `fixedHonest … t
  (assembleWord …)` gives `Reduces` of the honest column test (`Reduces.of_mixture`, `ε = 0`).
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

variable {Sid : Type} [Global.Session Sid]

variable (Sid) in
/-- **Every draw of the honest column test at a fixed challenge**, with both tables seeded: the
same eight draws, with the same types and laws, as the sender column test. Its law is
`tape Sid k Q` and its word `tapeWord Sid k Q`. -/
abbrev HonestTape (k Q : ℕ) := SenderTape Sid k Q

namespace HonestTape
variable {k Q : ℕ} (t : HonestTape Sid k Q)

/-- The local table of the honest run: the seeded table with the challenge matrices written in,
and the first packet programmed on the permuted columns, the honest slot `a₀` replaced by the
challenge keys (no hybrid column). -/
def honestTable (C : Switch.Challenge (shape k)) : (shape k).Table :=
  t.table ((shape k).bits.symm 0) ∅ ((shape k).bits.symm 0) C

end HonestTape

/-! ## The test on a fixed tape -/

variable [DecidableEq Sid] {k : ℕ} (E : (shape k).Encoding Sid) (sid : Sid)
  {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- **The honest test on a fixed tape** `t` and challenge word `w`: one book execution against the
caller, from the foreign table, the coins and first packet of the tape and the patched local
table. The caller's own samples and measurements are its only randomness. -/
def fixedHonest (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (fake : Bool) {Q : ℕ}
    (t : HonestTape Sid k Q) (w : List Bool) : PMF Bool :=
  PublicRun.observeBook sid E Y ρ t.base t.sender t.receiver.choice t.receiver.matrix fake
    (t.honestTable (challengeOf k w)) t.first

/-- **X5t: the honest column test is a tape mixture of fixed-tape tests.** For every caller with
at most `Q` public evaluations, the word test of the both-honest column test at context `c` and
sample word `x` draws a tape from `tape Sid k Q` and runs `fixedHonest` on the challenge word
computed by `assembleWord` from the context word and the sample. -/
theorem honest_tape (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) (fake : Bool)
    (c : Context k) (x : List Bool) :
    wordTest k (honestTest k E sid Y ρ fake) c x =
      (tape Sid k Q).bind fun t => fixedHonest E sid Y ρ fake t
        (assembleWord (k, encProd encBits encBits (contextWord k c, x))) := by
  rw [wordTest_eq_word, ← honest_poly_shape k E sid Y ρ hq fake]
  simp only [seededTest, testAt, seededHonestView, honestAt, Switch.mix, Switch.initial,
    tape, PMF.bind_bind, PMF.pure_bind]
  iterate 8 refine congrArg _ (funext fun _ => ?_)
  rfl

/-! ## The mixture form consumed by X5f -/

/-- **From a fixed-tape machine to `Reduces`.** If a QPT family `M` with advice, on the input
`encProd (encProd (tapeWord t, contextWord k (c k)), x)`, has exactly the law of the fixed-tape
honest test of `t` at the challenge word `assembleWord (k, encProd (contextWord k (c k), x))`,
then the honest column test reduces (`Reduces.of_mixture` with `ε = 0`; tape word length
`tapeBits`). -/
theorem honest_mixture {W Ref : ℕ → Type} [∀ k, Wires (W k)] [∀ k, Fintype (Ref k)]
    [∀ k, DecidableEq (Ref k)] (E : ∀ k, (shape k).Encoding Sid)
    (Y : ∀ k, (E k).CallerProgram (W k) Bool) (ρ : ∀ k, Device (W k) (Ref k))
    {q : ℕ → ℕ} (hq : PolynomiallyBounded q)
    (cost : ∀ k, OracleComp.IsCostBounded ((E k).count (W k)) (Y k) (q k))
    (fake : Bool) (c : ∀ k, Context k) (adv : QuantumAdvice) (M : ℕ → List Bool → Game)
    (hM : IsQPTWithAdvice adv encBool M)
    (run : ∀ k (t : HonestTape Sid k (q k)) (x : List Bool),
      M k (encProd encBits encBits (encProd encBits encBits
        (tapeWord Sid k (q k) t, contextWord k (c k)), x)) =
      fixedHonest (E k) sid (Y k) (ρ k) fake t
        (assembleWord (k, encProd encBits encBits (contextWord k (c k), x)))) :
    Reduces fun k => wordTest k (honestTest k (E k) sid (Y k) (ρ k) fake) (c k) := by
  refine Reduces.of_mixture (fun k => tape Sid k (q k)) (fun k => tapeWord Sid k (q k))
    (tapeBits_poly Sid hq) (fun k t => (length_tapeWord k (q k) t).le) adv M hM
    (fun k => contextWord k (c k)) (contextWord_polynomial c) 0 negligible_zero fun k x => ?_
  rw [honest_tape (E k) sid (Y k) (ρ k) (cost k) fake (c k) x]
  simp only [run, Game.advantage_self, Pi.zero_apply, le_refl]

end QromOT.BatchOT.Grouped.Lattice.Certified
