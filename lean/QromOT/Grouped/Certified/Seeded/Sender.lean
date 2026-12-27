import QromOT.Grouped.Certified.Seeded.Compile
import QromOT.Grouped.FirstGame

/-! # The corrupt-sender column test on a seeded table

`Switch.test key (E.senderView sid enc key Y ρ b) A a` draws a uniform local table `T`, patches
the `n k` matrix cells with the challenge (`S.matrices.write T C.1`), reprograms the inner and
outer cells of the first packet (`program`, inside `Switch.initial`), and runs the plain real
execution (`plainReal sid {0} S`) against the caller `Y` with a uniform foreign table.

`sender_seeded`: for **every fixed challenge** `C`, and every caller `Y` whose public evaluations
cost at most `Q` (`E.count`), the output law is unchanged when the uniform local table is replaced
by `H c` for a uniform seed `c`, for any family `H` fooling functions of
`2 * (Q + honestReads S)` table entries. The degree counts

* `Q` coherent table queries of the caller (the quantum caller of `E.CallerProgram`, with its
  device state `ρ` entangled with any reference: `FS.Seeded.seeded_run_dep`),
* at most `honestReads S` classical reads by the honest parties over the whole execution
  (`Steps.lean`: each of the five read programs runs at most once, independently of the number
  of activations),
* no reads for setup, the matrix patches or the reprogramming: they overwrite cells pointwise
  with values independent of the table (`Pointwise`), so a read of an overwritten cell reads
  nothing.

`sender_poly`: the same with the per-purpose polynomial hash family `table h` of `Family.lean`.
The foreign table, the coins of both parties and of the test are unchanged.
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

/-- The column test at a fixed local table; `Switch.test` is its uniform mixture (`test_mix`). -/
def testAt (key : ProbComp P.KeyCoins) (f : Switch.View S) (A : Finset S.A) (a : S.A)
    (C : Switch.Challenge S) (T : S.Table) : PMF Bool :=
  (𝒰 (S.A → Switch.Column S)).bind fun x =>
    (samplePi (ι := S.A) (samplePi (ι := S.G) key)).eval.bind fun r =>
      f (S.matrices.write T C.1) (Function.update (Switch.columns (S := S) C.1 A x r) a C.2) r

theorem test_mix (key : ProbComp P.KeyCoins) (f : Switch.View S) (A : Finset S.A) (a : S.A)
    (C : Switch.Challenge S) : Switch.test key f A a C = (𝒰 S.Table).bind (testAt key f A a C) :=
  rfl

/-- **The seeded column test**: the uniform local table replaced by `H c` for a uniform seed. -/
def seededTest {D : Type} [Fintype D] [Nonempty D] (H : D → S.Table)
    (key : ProbComp P.KeyCoins) (f : Switch.View S) (A : Finset S.A) (a : S.A) : Switch.Test S :=
  fun C => (𝒰 D).bind fun c => testAt key f A a C (H c)

variable [LocalCodec S.codec] {Sid : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)
  {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
  {D : Type} [Fintype D] [Nonempty D] {H : D → S.Table}

/-- The core replacement: one plain run on a pointwise overwrite of the table. -/
theorem play_replaces (Y : E.CallerProgram W Bool) (ok : E.allowed sid {0} Y) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q) (ρ : Device W Ref)
    (hH : FoolsLocal (2 * (Q + honestReads S)) H) {Wt : S.Table → S.Table} (hW : Pointwise Wt)
    (r : S.Receiver) (s : S.Sender) (B : Base S Sid) :
    Replaces H fun T =>
      E.play (plainReal sid {0} S) (PMF.pure (({r, s} : S.Memory), fresh sid B (Wt T))) Y ρ := by
  let T₀ : S.Table := fun _ => Classical.ofNonempty
  have hl := compile_local E sid (Ref := Ref) hW {0} Y {r, s} (fresh sid B T₀) hq
  rw [budget_init] at hl
  refine (Replaces.closed hl hH ρ).congr fun T => ?_
  exact (play_plain E sid {0} Y ok _ B (Wt T) _ (foreign_fresh sid B (Wt T) T₀) ρ).symm

variable [Fintype Sid] [Nonempty P.OutSeed] [Nonempty S.codec.Random]
  [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  [Nonempty S.D] (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)

/-- **Seeded sender column test.** For every fixed challenge, every branch `b` of the view, every
hybrid set `A` and switched branch `a`, and every caller with at most `Q` public evaluations, a
table family fooling functions of `2 * (Q + honestReads S)` entries gives exactly the law of the
uniform table. -/
theorem sender_seeded (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (ok : E.allowed sid {0} Y)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (hH : FoolsLocal (2 * (Q + honestReads S)) H) (b : S.A) (A : Finset S.A) (a : S.A)
    (C : Switch.Challenge S) :
    seededTest H key (E.senderView sid enc key Y ρ b) A a C =
      Switch.test key (E.senderView sid enc key Y ρ b) A a C := by
  change Replaces H (testAt key (E.senderView sid enc key Y ρ b) A a C)
  unfold testAt senderView Switch.mix Switch.initial continueReal
  refine Replaces.bind _ fun x => Replaces.bind _ fun y => Replaces.bind _ fun B =>
    Replaces.bind _ fun s => Replaces.bind _ fun r => Replaces.bind _ fun k =>
    Replaces.bind _ fun u => ?_
  exact play_replaces E sid Y ok hq ρ hH
    (Pointwise.slice _ _ (Pointwise.slice _ _ (Pointwise.slice _ _ Pointwise.id))) _ s B

/-- **Seeded sender column test with one polynomial per purpose**, of degree
`2 * (Q + honestReads S)`. -/
theorem sender_poly (h : Hashes S) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (ok : E.allowed sid {0} Y) {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (b : S.A) (A : Finset S.A) (a : S.A) (C : Switch.Challenge S) :
    seededTest (table h (k := 2 * (Q + honestReads S))) key (E.senderView sid enc key Y ρ b) A a C =
      Switch.test key (E.senderView sid enc key Y ρ b) A a C :=
  sender_seeded E sid enc key Y ρ ok hq (fools h _) b A a C

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
