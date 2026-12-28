import QromOT.Grouped.Certified.Seeded.HonestAux.Book
import QromOT.Grouped.Certified.Seeded.Sender
import QromOT.Grouped.BothHonest

/-! # The both-honest column test on a seeded table

`honestTest k E sid Y ρ fake = Switch.test key (E.honestView sid enc key Y ρ fake) ∅ a` (the two
key tests of `keyTests ∅`) draws a uniform local table `T`, patches the `n k` matrix cells with
the challenge, reprograms the inner and outer cells of the first packet (`program`, inside
`Switch.initial`), and runs the caller `Y` against the *book* machine
`PublicRun.act (mode fake (story T' s k b v))` at the patched table `T'` (`observeBook`,
`showBook`), not against `plainReal`: the first message is the uniform `k` of the switch, and the
correction is the book's. So the sender argument (`play_plain`) does not apply; instead the book
machine is simulated by a lazy machine that reads the reply and the one shown payload on demand
(`HonestAux/Lazy.lean`, `HonestAux/Book.lean`), which is table-local with budget
`Q + replyReads S + payloadReads S ≤ Q + honestReads S`.

`honest_seeded`: for **every fixed challenge** `C`, both values of `fake`, every hybrid set `A`
and switched branch `a`, and every caller with at most `Q` public evaluations (`E.count`), the
output law is unchanged when the uniform local table is replaced by `H c` for a uniform seed `c`,
for any family `H` fooling functions of `2 * (Q + honestReads S)` table entries — the same degree
as `sender_seeded`, so one family serves both tests. No `E.allowed` hypothesis is needed: the view
is already a compiled program.

`honest_poly`: the same with the per-purpose polynomial hash family `table h` of `Family.lean`;
for `shape k` its degree is `degree k Q = 2 * Q + 220 * k + 388` (`SenderDegree.lean`).
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Quantum.TableRegister Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Seeded
open scoped Classical

variable {P : Params} {S : Shape P}

/-- The book machine reads at most what the plain honest parties may read. -/
theorem book_reads : replyReads S + payloadReads S ≤ honestReads S := by
  unfold honestReads
  omega

variable [∀ x, Nonempty (S.Value x)] [LocalCodec S.codec]
  {Sid : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)
  {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
  {D : Type} [Fintype D] [Nonempty D] {H : D → S.Table}
  [Fintype Sid] [Nonempty P.OutSeed] [Nonempty S.codec.Random]
  [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  [Nonempty S.D] (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)

/-- **Seeded both-honest column test.** For every fixed challenge, both values of `fake`, every
hybrid set `A` and switched branch `a`, and every caller with at most `Q` public evaluations, a
table family fooling functions of `2 * (Q + honestReads S)` entries gives exactly the law of the
uniform table. -/
theorem honest_seeded (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (hH : FoolsLocal (2 * (Q + honestReads S)) H) (fake : Bool) (A : Finset S.A) (a : S.A)
    (C : Switch.Challenge S) :
    seededTest H key (E.honestView sid enc key Y ρ fake) A a C =
      Switch.test key (E.honestView sid enc key Y ρ fake) A a C := by
  change Replaces H (testAt key (E.honestView sid enc key Y ρ fake) A a C)
  unfold testAt honestView Switch.mix Switch.initial PublicRun.observeBook PublicRun.showBook
  refine Replaces.bind _ fun x => Replaces.bind _ fun y => Replaces.bind _ fun B =>
    Replaces.bind _ fun s => Replaces.bind _ fun r => Replaces.bind _ fun k =>
    Replaces.bind _ fun u => ?_
  exact Replaces.closed (q := Q + honestReads S)
    ((Lazy.book_local s k r.choice r.matrix fake E sid (Ref := Ref)
      (Pointwise.slice _ _ (Pointwise.slice _ _ (Pointwise.slice _ _ Pointwise.id))) Y _ _ hq).mono
      (Nat.add_le_add_left book_reads Q)) hH ρ

/-- **Seeded both-honest column test with one polynomial per purpose**, of degree
`2 * (Q + honestReads S)`. -/
theorem honest_poly (h : Hashes S) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) (fake : Bool)
    (A : Finset S.A) (a : S.A) (C : Switch.Challenge S) :
    seededTest (table h (k := 2 * (Q + honestReads S))) key
        (E.honestView sid enc key Y ρ fake) A a C =
      Switch.test key (E.honestView sid enc key Y ρ fake) A a C :=
  honest_seeded E sid enc key Y ρ hq (fools h _) fake A a C

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
