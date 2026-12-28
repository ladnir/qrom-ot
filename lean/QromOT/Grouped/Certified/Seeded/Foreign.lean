import QromOT.Grouped.Certified.Seeded.ForeignAux.Family

/-! # The corrupt-sender column test with every exponential table seeded

## Every random draw of the sender column test at a fixed challenge

`Switch.test key (E.senderView sid enc key Y ρ b) A a C` (`KeyTest.lean`, `FirstGame.lean`,
`FirstSwitch.lean`, `RealRun.lean`) draws, in this order (sizes for `shape k`, where
`n k = k + 1` groups, `S.A = Fin 2 → ZMod 2` has four branches, `Bits m = Fin m → ZMod 2`):

| # | draw | type | law | size for `shape k` |
|---|---|---|---|---|
| 1 | local table `T` | `S.Table = (x : Σ d, S.Input d) → S.Answer d` | uniform | exponential: **seeded** by W7 (`sender_seeded`) |
| 2 | hybrid columns `x` | `S.A → S.G → P.Key` | uniform | `4 (k+1) keySize k` bits |
| 3 | key coins `r` | `S.A → S.G → P.KeyCoins` | `samplePi (samplePi key)` | `4 (k+1) kcSize k` bits |
| 4 | foreign table `B` | `Base S Sid = (p : Sid × S.Address) → S.Value p.2` | uniform | exponential: **seeded here** |
| 5 | sender coins `s` | `S.Sender` | `S.senderCoins enc` | `base : P.Row → P.L` (`(2k+2) label k` bits), `difference : {δ : P.L // π δ = 1}` (uniform, `≤ label k` bits), `salt : Bits (2k)`, `offsets : ZMod 2 → Bits 0`, `coins : S.G → ZMod 2 → P.EncCoins` (`2 (k+1) ecSize k` bits, `samplePi enc`), `randomness : S.G → S.A → P.L` (`4 (k+1) label k` bits), `finalSalt : Bits (k+1)` |
| 6 | receiver coins | `S.Receiver` | `S.receiverCoins key` | `choice : S.G → S.A` (`2 (k+1)` bits), `key : S.G → P.KeyCoins` (`samplePi key`), `z, l : S.G → P.Pad` (`2 (k+1)²` bits each), `matrix : Fin (k+1) → Fin (k+1) → ZMod 2` |
| 7 | first packet `k` | `S.First = S.G → P.Key × S.D` | uniform (`Switch.initial`) | `(k+1) (keySize k + 4 (k+1))` bits |
| 8 | masks `u` | `S.Masks = S.G × S.A → P.Pad` | uniform (`Switch.initial`) | `8 (k+1)²` bits |

The run itself, `E.play (plainReal sid {0} S) (PMF.pure (m, fresh sid B T)) Y ρ`, has
deterministic honest transitions (`PMF.pure`) and the empty programming cache; its only other
randomness is the caller's own: the samples (`Fin (n+1)`) and measurements of `Y`.

So draws 2, 3, 5–8 have polynomially many bits (all widths are the polynomially bounded size
functions of `Certified/Sizes.lean`), and the two exponential draws 1 and 4 are the tables.

## Results

* `play_foreign`: one plain run, as a function of the foreign table, is replaced exactly by a family
  fooling functions of `2 * Q` entries, `Q` the caller's public evaluations (`foreign_compile`;
  the honest parties never read a foreign cell, programming never reads the table).
* `seededView G`: the sender view with `B` drawn as `G c` for a uniform seed `c`.
* **`sender_seeded_all`**: for every fixed challenge `C`, the column test with the local table from
  `H` (fooling `2 * (Q + honestReads S)` entries) and the foreign table from `G` (fooling `2 * Q`
  entries) has exactly the law of `Switch.test` with both tables uniform.
* `sender_poly_all`: the same with one polynomial per purpose for each table, of degrees
  `2 * (Q + honestReads S)` (local) and `2 * Q` (foreign).
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Quantum.TableRegister Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Seeded
open scoped Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {P : Params} {S : Shape P} [∀ x, Nonempty (S.Value x)]
  [LocalCodec S.codec] {Sid : Type} [DecidableEq Sid] [Fintype Sid] (E : S.Encoding Sid) (sid : Sid)
  {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
  {D' : Type} [Fintype D'] [Nonempty D'] {G : D' → Base S Sid}

omit [LocalCodec S.codec] in
/-- **The foreign replacement of one plain run**: a family of foreign tables fooling functions of
`2 * Q` entries gives the law of the uniform foreign table, for every memory and local table. -/
theorem play_foreign (Y : E.CallerProgram W Bool) (ok : E.allowed sid {0} Y) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q) (ρ : Device W Ref)
    (hG : FoolsLocal (2 * Q) G) (m : S.Memory) (T : S.Table) :
    Replaces G fun B => E.play (plainReal sid {0} S) (PMF.pure (m, fresh sid B T)) Y ρ := by
  have hl := foreign_compile E sid Ref (fun _ => T) (act {0} T) T Y m
    Cslib.Crypto.Protocols.UC.ProgrammableRO.empty hq
  refine (Replaces.closed hl hG ρ).congr fun B => ?_
  exact (play_plain E sid {0} Y ok m B T _ (ForeignEq.refl _ _) ρ).symm

variable [Nonempty P.OutSeed] [Nonempty S.codec.Random]
  [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  [Nonempty S.D] (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)

/-- The sender view at a fixed foreign table: the coins of both parties and the first packet. -/
def senderAt (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (b : S.A) (B : Base S Sid) :
    Switch.View S :=
  Switch.mix (S.senderCoins enc).eval fun s => Switch.mix (S.receiverCoins key).eval fun r =>
    Switch.initial r b (E.continueReal sid Y ρ B s)

omit [LocalCodec S.codec] in
theorem senderView_mix (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (b : S.A) :
    E.senderView sid enc key Y ρ b =
      Switch.mix (𝒰 (Base S Sid)) (senderAt E sid enc key Y ρ b) := rfl

/-- **The seeded sender view**: the foreign table is `G c` for a uniform seed `c`. -/
def seededView (G : D' → Base S Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (b : S.A) :
    Switch.View S :=
  Switch.mix (𝒰 D') fun c => senderAt E sid enc key Y ρ b (G c)

omit [LocalCodec S.codec] in
theorem senderAt_replaces (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (ok : E.allowed sid {0} Y) {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (hG : FoolsLocal (2 * Q) G) (b : S.A) (T : S.Table) (K : S.A → Switch.Column S)
    (r : S.A → Switch.Coin S) :
    Replaces G fun B => senderAt E sid enc key Y ρ b B T K r := by
  unfold senderAt Switch.mix Switch.initial continueReal
  refine Replaces.bind _ fun s => Replaces.bind _ fun r => Replaces.bind _ fun k =>
    Replaces.bind _ fun u => ?_
  exact play_foreign E sid Y ok hq ρ hG _ _

omit [LocalCodec S.codec] in
/-- The foreign replacement at every fixed local table of the column test. -/
theorem testAt_foreign (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (ok : E.allowed sid {0} Y) {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (hG : FoolsLocal (2 * Q) G) (b : S.A) (A : Finset S.A) (a : S.A)
    (C : Switch.Challenge S) (T : S.Table) :
    testAt key (seededView E sid enc key G Y ρ b) A a C T =
      testAt key (E.senderView sid enc key Y ρ b) A a C T := by
  rw [senderView_mix]
  unfold testAt seededView Switch.mix
  exact congrArg _ (funext fun x => congrArg _ (funext fun r =>
    senderAt_replaces E sid enc key Y ρ ok hq hG b _ _ _))

/-- **Seeded sender column test, all tables.** For every fixed challenge `C`, every branch `b`,
hybrid set `A` and switched branch `a`, and every allowed caller with at most `Q` public
evaluations: drawing the local table from a family `H` fooling functions of
`2 * (Q + honestReads S)` entries and the foreign table from a family `G` fooling functions of
`2 * Q` entries gives exactly the law of the column test with both tables uniform. Every
remaining draw is over a type of polynomially many bits (the table at the top of this file). -/
theorem sender_seeded_all {D : Type} [Fintype D] [Nonempty D] {H : D → S.Table}
    (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (ok : E.allowed sid {0} Y) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (hH : FoolsLocal (2 * (Q + honestReads S)) H) (hG : FoolsLocal (2 * Q) G)
    (b : S.A) (A : Finset S.A) (a : S.A) (C : Switch.Challenge S) :
    seededTest H key (seededView E sid enc key G Y ρ b) A a C =
      Switch.test key (E.senderView sid enc key Y ρ b) A a C := by
  refine Eq.trans ?_ (sender_seeded E sid enc key Y ρ ok hq hH b A a C)
  unfold seededTest
  exact congrArg _ (funext fun c => testAt_foreign E sid enc key Y ρ ok hq hG b A a C (H c))

/-- **Seeded sender column test, all tables, one polynomial per purpose and table**: the local
table `table h` with `2 * (Q + honestReads S)` coefficients per field component, the foreign table
`foreignTable f` with `2 * Q`. -/
theorem sender_poly_all (h : Hashes S) (f : ForeignHashes S Sid) (Y : E.CallerProgram W Bool)
    (ρ : Device W Ref) (ok : E.allowed sid {0} Y) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (b : S.A) (A : Finset S.A) (a : S.A) (C : Switch.Challenge S) :
    seededTest (table h (k := 2 * (Q + honestReads S)))
        key (seededView E sid enc key (foreignTable f (k := 2 * Q)) Y ρ b) A a C =
      Switch.test key (E.senderView sid enc key Y ρ b) A a C :=
  sender_seeded_all E sid enc key Y ρ ok hq (fools h _) (foreign_fools f _) b A a C

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
