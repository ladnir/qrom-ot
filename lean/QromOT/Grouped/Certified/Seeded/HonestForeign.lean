import QromOT.Grouped.Certified.Seeded.HonestForeignAux.Ambient
import QromOT.Grouped.Certified.Seeded.HonestDegree
import QromOT.Grouped.Certified.Seeded.ForeignPoly

/-! # The both-honest column test with every exponential table seeded

## Every random draw of the honest column test at a fixed challenge

`honestTest k E sid Y ρ fake C = Switch.test key (E.honestView sid enc key Y ρ fake) ∅ a₀ C`
(`a₀ = S.bits.symm 0`; `BothHonest.lean`, `KeyTest.lean`, `FirstSwitch.lean`, `PublicKey.lean`,
`PublicLaw.lean`) draws, in this order (sizes for `shape k`, `n k = k + 1` groups, as in
`ForeignAux/Draws.lean`):

| # | draw | type | law | size for `shape k` |
|---|---|---|---|---|
| 1 | local table `T` | `S.Table` | uniform | exponential: **seeded** by W8 (`honest_seeded`) |
| 2 | hybrid columns `x` | `S.A → S.G → P.Key` | uniform | `4 n keySize` bits (`columns_card`) |
| 3 | key coins `r` | `S.A → S.G → P.KeyCoins` | `samplePi (samplePi key)` | `4 n kcSize` bits (`coins_card`) |
| 4 | foreign table `B` | `Base S Sid` | uniform | exponential: **seeded here** |
| 5 | sender coins `s` | `S.Sender` | `S.senderCoins enc` | `≤ senderBits k` bits (`sender_card`) |
| 6 | receiver coins | `S.Receiver` | `S.receiverCoins key` | `≤ receiverBits k` bits (`receiver_card`) |
| 7 | first packet `k` | `S.First` | uniform (`Switch.initial`) | `n (keySize + 4 n)` bits (`first_card`) |
| 8 | masks `u` | `S.Masks` | uniform (`Switch.initial`) | `8 n²` bits (`masks_card`) |

These are the draws of the sender test (`Foreign.lean`) with the same types and laws. The run
itself, `showBook T' sid E Y ρ B (mode fake (story T' s k r.choice r.matrix))`, is the closed
compiled program `closed (E.compile sid (fun _ => T') (PublicRun.act F) Y (.start none none)
(Checkpoint.ambient sid B)) ρ`: the book machine `PublicRun.act F` is a deterministic function of
the clock, and the book `F` is a function of the patched local table `T'` and of the drawn coins
only (never of `B`). Its only other randomness is the caller's own: samples and measurements.

So draws 2, 3, 5–8 have at most `drawBits k` bits in all, polynomial (`drawBits_poly`), and with
the explicit hashes the two seeds have `degree k Q * Σ_d fieldWidth k d` and
`2 * Q * Σ_d foreignWidth Sid k d` bits (`seed_card`, `foreignSeed_card`). The total,
`honestBits Sid q k`, is polynomial for a polynomial caller budget `q` (`honestBits_poly`).

## Results

* `honestAt`, `honestView_mix`: the honest view at a fixed foreign table; `honestView` is its
  uniform mixture.
* `honestAt_replaces`: as a function of the foreign table, at every fixed local table, the honest
  view is replaced exactly by a family fooling functions of `2 * Q` entries. The book machine
  never reads a foreign cell (its book is a function of the local table; `Lazy.book_local` is the
  local step and is not needed here); the caller's evaluations are the only foreign queries
  (`ambient_local`). No `E.allowed` hypothesis is used.
* `seededHonestView G`: the honest view with `B` drawn as `G c` for a uniform seed `c`.
* **`honest_seeded_all`** (Appendix C): for every fixed challenge, both tables seeded give the
  law of the uniform-table test. `honest_seeded_tables` is the same without the (unused)
  `E.allowed` hypothesis.
* `honest_poly_all`, **`honest_poly_shape`**: with one polynomial per purpose for each table; for
  `shape k` with `polyHashes k` (degree `degree k Q`) and `polyForeign Sid k` (degree `2 * Q`),
  the seeded honest test equals `honestTest k E sid Y ρ fake`.
-/
noncomputable section

namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Seeded
open scoped Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {P : Params} {S : Shape P} [∀ x, Nonempty (S.Value x)] [LocalCodec S.codec]
  {Sid : Type} [DecidableEq Sid] [Fintype Sid] (E : S.Encoding Sid) (sid : Sid)
  {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
  {D D' : Type} [Fintype D] [Nonempty D] [Fintype D'] [Nonempty D']
  {H : D → S.Table} {G : D' → Base S Sid}
  [Nonempty P.OutSeed] [Nonempty S.codec.Random]
  [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  [Nonempty S.D] (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)

/-- The both-honest view at a fixed foreign table: the coins of both parties and the first
packet, then the book execution. -/
def honestAt (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (fake : Bool) (B : Base S Sid) :
    Switch.View S :=
  Switch.mix (S.senderCoins enc).eval fun s => Switch.mix (S.receiverCoins key).eval fun r =>
    Switch.initial r (S.bits.symm 0) fun T k _ =>
      PublicRun.observeBook sid E Y ρ B s r.choice r.matrix fake T k

/-- **The seeded honest view**: the foreign table is `G c` for a uniform seed `c`. -/
def seededHonestView (G : D' → Base S Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (fake : Bool) : Switch.View S :=
  Switch.mix (𝒰 D') fun c => honestAt E sid enc key Y ρ fake (G c)

omit [LocalCodec S.codec] in
theorem honestView_mix (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (fake : Bool) :
    E.honestView sid enc key Y ρ fake =
      Switch.mix (𝒰 (Base S Sid)) (honestAt E sid enc key Y ρ fake) := rfl

omit [LocalCodec S.codec] in
/-- **The foreign replacement of the honest view** at every fixed local table, columns and key
coins: the book execution is a compiled program at the ambient state, table-local in the foreign
table with the caller's evaluations as the only queries. -/
theorem honestAt_replaces (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) (hG : FoolsLocal (2 * Q) G)
    (fake : Bool) (T : S.Table) (K : S.A → Switch.Column S) (r : S.A → Switch.Coin S) :
    Replaces G fun B => honestAt E sid enc key Y ρ fake B T K r := by
  unfold honestAt Switch.mix Switch.initial PublicRun.observeBook PublicRun.showBook
  refine Replaces.bind _ fun s => Replaces.bind _ fun r => Replaces.bind _ fun k =>
    Replaces.bind _ fun u => ?_
  exact Replaces.closed (ambient_local E sid Ref _ _ Y _ hq) hG ρ

omit [LocalCodec S.codec] in
/-- The foreign replacement at every fixed local table of the honest column test. -/
theorem honestTestAt_foreign (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) (hG : FoolsLocal (2 * Q) G)
    (fake : Bool) (A : Finset S.A) (a : S.A) (C : Switch.Challenge S) (T : S.Table) :
    testAt key (seededHonestView E sid enc key G Y ρ fake) A a C T =
      testAt key (E.honestView sid enc key Y ρ fake) A a C T := by
  rw [honestView_mix]
  unfold testAt seededHonestView Switch.mix
  exact congrArg _ (funext fun x => congrArg _ (funext fun r =>
    honestAt_replaces E sid enc key Y ρ hq hG fake _ _ _))

/-- `honest_seeded_all` without the `E.allowed` hypothesis, which the honest test never uses. -/
theorem honest_seeded_tables (Y : E.CallerProgram W Bool) (ρ : Device W Ref) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (hH : FoolsLocal (2 * (Q + honestReads S)) H) (hG : FoolsLocal (2 * Q) G)
    (fake : Bool) (A : Finset S.A) (a : S.A) (C : Switch.Challenge S) :
    seededTest H key (seededHonestView E sid enc key G Y ρ fake) A a C =
      Switch.test key (E.honestView sid enc key Y ρ fake) A a C := by
  refine Eq.trans ?_ (honest_seeded E sid enc key Y ρ hq hH fake A a C)
  unfold seededTest
  exact congrArg _ (funext fun c =>
    honestTestAt_foreign E sid enc key Y ρ hq hG fake A a C (H c))

set_option linter.unusedVariables false in
/-- **Seeded both-honest column test, all tables.** For every fixed challenge `C`, both values of
`fake`, every hybrid set `A` and switched branch `a`, and every caller with at most `Q` public
evaluations: drawing the local table from a family `H` fooling functions of
`2 * (Q + honestReads S)` entries and the foreign table from a family `G` fooling functions of
`2 * Q` entries gives exactly the law of the column test with both tables uniform. Every
remaining draw is over a type of polynomially many bits (the table at the top of this file).
The statement is the fixed interface of Appendix C; its `ok` is not needed by the proof. -/
theorem honest_seeded_all (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (ok : E.allowed sid ∅ Y) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (hH : FoolsLocal (2 * (Q + honestReads S)) H) (hG : FoolsLocal (2 * Q) G)
    (fake : Bool) (A : Finset S.A) (a : S.A) (C : Switch.Challenge S) :
    seededTest H key (seededHonestView E sid enc key G Y ρ fake) A a C =
      Switch.test key (E.honestView sid enc key Y ρ fake) A a C :=
  honest_seeded_tables E sid enc key Y ρ hq hH hG fake A a C

/-- **Seeded both-honest column test, all tables, one polynomial per purpose and table**: the local
table `table h` with `2 * (Q + honestReads S)` coefficients, the foreign table `foreignTable f`
with `2 * Q`. -/
theorem honest_poly_all (h : Hashes S) (f : ForeignHashes S Sid) (Y : E.CallerProgram W Bool)
    (ρ : Device W Ref) {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (fake : Bool) (A : Finset S.A) (a : S.A) (C : Switch.Challenge S) :
    seededTest (table h (k := 2 * (Q + honestReads S))) key
        (seededHonestView E sid enc key (foreignTable f (k := 2 * Q)) Y ρ fake) A a C =
      Switch.test key (E.honestView sid enc key Y ρ fake) A a C :=
  honest_seeded_tables E sid enc key Y ρ hq (fools h _) (foreign_fools f _) fake A a C

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded

/-! ### The honest test of the growing instance -/

namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice QromOT.BatchOT.Grouped.Lattice.FourWay
open FS.Seeded FS.Growing

variable {Sid : Type} [Global.Session Sid]

variable (Sid) in
/-- All bits drawn by the seeded honest test of `shape k` at caller budget `q k`, with the
explicit hashes: the local seed, the foreign seed, and the remaining draws. -/
def honestBits (q : ℕ → ℕ) (k : ℕ) : ℕ :=
  degree k (q k) * ∑ d, fieldWidth k d + 2 * q k * ∑ d, foreignWidth Sid k d + drawBits k

variable (Sid) in
/-- **Every draw of the seeded honest test has polynomially many bits** in all, for a polynomial
caller budget. -/
theorem honestBits_poly {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :
    PolynomiallyBounded (honestBits Sid q) :=
  ((seedBits_poly hq).add (foreignSeedBits_poly Sid hq)).add drawBits_poly

/-- **Seeded honest test of `shape k`, all tables, explicit hashes.** For every challenge and both
values of `fake`, the local table from `polyHashes k` with `degree k Q = 2 * Q + 220 * k + 388`
coefficients per purpose and the foreign table from `polyForeign Sid k` with `2 * Q` coefficients
give exactly `honestTest k E sid Y ρ fake`. -/
theorem honest_poly_shape (k : ℕ) [DecidableEq Sid] (E : (shape k).Encoding Sid) (sid : Sid)
    {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Y : E.CallerProgram W Bool) (ρ : Device W Ref) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q) (fake : Bool)
    (C : Switch.Challenge (shape k)) :
    seededTest (table (polyHashes k) (k := degree k Q)) (key k)
        (seededHonestView E sid (enc k) (key k) (foreignTable (polyForeign Sid k) (k := 2 * Q))
          Y ρ fake) ∅ ((shape k).bits.symm 0) C =
      honestTest k E sid Y ρ fake C :=
  honest_poly_all E sid (enc k) (key k) (polyHashes k) (polyForeign Sid k) Y ρ hq fake ∅ _ C

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
