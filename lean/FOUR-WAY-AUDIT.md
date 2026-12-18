# Four-way batch OT: audit of the QPT handoff and work plan

Audited at `810f975` (branch `claude/lean-proofs-qpt-handoff-374b02`), toolchain `v4.37.0-rc2`.
Companion to `lean/FOUR-WAY-QPT.md` (the handoff). Nothing in the repository was changed
other than this file. All Lean in this document was elaborated with `lake env lean` from
`lean/` unless it is explicitly marked "shape only".

Baseline checks, run at this commit:

- `lake build Checks QromOT.Grouped QromOT.Theorem` : `Build completed successfully (23377 jobs)`.
- `lake env lean -DwarningAsError=true Verify.lean` : `PASS 1524 OT and 927 CSLib modules, 72346 declarations`.

The handoff's counts (1,524 / 927 / 72,346) are correct.

## 0. Executive summary

1. The handoff describes the remaining work accurately in kind but understates it in size.
   `QromOT/Grouped` (206 files, about 17.5k lines) contains the complete information-theoretic
   and reduction-shape argument and **no** efficiency content at all: no `Deployment`, no
   `Presentation`, no codec, no `IsPPTOn`/`IsOraclePPTOn` fact, no concrete
   `(shape k).Encoding Sid`. The binary analogs of what is missing are about 45k lines
   (`Efficiency/Honest` 10.6k, `Efficiency/Simulator` 16.7k, `Regev/Sampling` 7.5k,
   `Efficiency/Reduction` 10k). A realistic estimate for four-way is 25k to 45k new lines.
2. The glue between `gaussian_reduction` and CSLib `EmulatesOn` is **done** (Appendix A, 430
   lines, sorry-free, axioms `propext`, `Classical.choice`, `Quot.sound`). It reduces the public
   theorem to four leaf obligations: (L1) a concrete encoding and word presentations,
   (L2) the honest `DepQPTCertificate`, (L3) a controller certificate plus a state-size bound,
   (L4) the column tests.
3. The `AQ`/`AR` mismatch is real but costs three lines: instantiate `gaussian_reduction`
   pointwise in `k` (`run_bound` in Appendix A). Do not touch `gaussian_execution`.
4. `Implemented` (exact equality on every word) is stronger than what the binary proof ever
   established. I recommend the weaker predicate `Reduces` (advantage domination up to a
   negligible term). It is implied by `Implemented`, suffices for the LWE step
   (`charge_negligible'`, proved), and admits the binary tape-fixing technique
   (`Reduces.of_mixture`, proved). This needs the author's approval (Q1).
5. New finding, not in the handoff: three executable definitions enumerate finite types in a
   choice-defined order (`Reads.gather` via `Fintype.equivFin`, `Slice.writes` via
   `Finset.univ.toList`, `Extract.extract` via `toList.argmax`). A uniform word program cannot
   reproduce an unspecified order. These need canonical enumerations before the honest and
   controller certificates can be proved (Q2, package D0).

## A. Architecture map

### A.1 CSLib target notions (printed)

```lean
def Computational.Global.EmulatesOn {n} {d : Deployment n} {B : Boundary n} {N N' : Network}
    (G : Setup d) (p : Profile d B N) (t : Profile d B N') (X : Family d B N) (F : Family d B N') : Prop :=
  ∀ (A : Adversary d B N), p.Eligible A → ∃ S, Witness G p t X F A S

def Profile.Eligible p A :=
  QMachine.IsDepQPTFamily (fun k C => (GlobalPort.routeAccess (A k)).machine k C)
      (p.network.words.sum d.port.words) B.control.words
      (DepWordInterface.lendSum p.network.lend d.port.lend) B.control.lend ∧ p.adversary A

structure Witness G p t X F A S : Prop where
  eligible : t.Eligible S
  carry : ∀ C (Z : Tester d B C), p.Tests A C Z → t.Tests S C Z
  close : ∀ C (Z : Tester d B C), p.Tests A C Z → AdviceClose (run G X A C Z) (run G F S C Z)

def Profile.Tests p A C Z :=
  UniformTester (DepQEnvironmentOn.diagonal fun k => GlobalPort.bindEnv (outside (d.held k) (d.owner k) C) (Z k))
      ((B.party.words.sum B.control.words).sum d.port.words)
      (lendSum (lendSum B.party.lend B.control.lend) d.port.lend) ∧ p.tester A C Z

def QMachine.IsDepQPTFamily M iI iE lendI lendE := Nonempty (DepQPTCertificate M iI iE lendI lendE)

def Cslib.Crypto.QuantumAdviceDecisionLWE n m w noise :=
  QuantumAdviceIndistinguishable (LWE.realEnsemble n m w noise) (LWE.uniformEnsemble n m w)
```

`Profile.all` sets `adversary` and `tester` to `True`. `DepQPTCertificate` has fields `codec`,
`own`, `init : IsPPTOn`, `handle : IsOraclePPTOn`, `normalize`, `lendCard`, `growth`,
`growth_poly`, `preserve`, `elementary`. `AdviceClose x y` is negligible advantage for every
polynomial-length advice word family. Files:
`.lake/packages/cslib-frontier/CslibFrontier/.../ComputationalGlobal.lean`, `Computational.lean`,
`LWE/QuantumAdvice.lean`, `QPT/AdviceOutput.lean`.

### A.2 Binary chain

```
QromOT.regev_realizes_ot                     QromOT/Theorem.lean
  <- gaussian_global_ot                      QromOT/Regev/GlobalSecurity.lean:53
  <- strict_global_ot                        QromOT/Efficiency/Execution/GlobalOT.lean:45
  <- witness_of_sender                       QromOT/Efficiency/Realization/Witness.lean:33
       eligible : CertifiedGlobalComp.certificate (compSim A controller)
       carry    : trivial for Profile.all
       close    : ledger / input_ledger / MatrixCharge.negligible   (Realization/Ledger.lean, Execution/TestLedger.lean)
                  joint_budget, advised_absorption, port_budget_of_advice (Execution/JointCost, GlobalAbsorb, WordClock)
                  seeded tests + fix_tape (Execution/Tests, Close, FixTape)
  honest side   : HonestQPTFamily.certificate (Efficiency/Honest/*), explicitReal (Execution/Profile, ExplicitError)
```

Printed public statement:

```lean
QromOT.regev_realizes_ot : ∀ {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid),
  QuantumAdviceDecisionLWE FS.Growing.n FS.Growing.samples FS.Growing.width FS.Growing.Regev.gaussianNoise →
    Nonempty (DepQPTCertificate
        (fun k C => GlobalPort.bindTarget
          ((CertifiedProfile.explicitReal RegevSample.D sid RegevInstance.control (RegevInstance.data sid)).protocol k) k C)
        (CertifiedSetupWords.words RegevSample.F sid) (HonestQPTFamily.exported RegevSample.D)
        (CertifiedSetupWords.presentation RegevSample.F sid).lend HonestQPTFamily.lendCard) ∧
    Computational.Global.EmulatesOn (CertifiedSetupWords.setup RegevSample.F sid)
      (CertifiedProfile.source RegevSample.F RegevSample.D sid RegevInstance.control)
      (CertifiedProfile.target RegevSample.F RegevSample.D sid RegevInstance.control)
      (CertifiedProfile.explicitReal RegevSample.D sid RegevInstance.control (RegevInstance.data sid))
      (CertifiedProfile.ideal RegevSample.D sid RegevInstance.control)
```

`gaussian_global_ot` and `strict_global_ot` have the same conclusion for a general control
presentation `external`, with hypotheses `hcap : PolynomiallyBounded cap`,
`control : ∀ k q r, (external.words.reply k q r).length ≤ cap k`, and `hard`
(`strict_global_ot` additionally takes `mask`, `full`, `format`, `noise`, `law`, `rates`).

Two facts about the binary theorem that matter for the four-way design:

- The certified real family is `explicitReal`, a sampled-tape protocol, not the abstract
  protocol. Sampling errors `εS`, `εR`, `simError` are zero for the Regev instance.
- Column tests were never shown to be *equal* to a QPT word test. The binary proof shows
  pointwise closeness to a seeded test and then fixes the tape (`CertifiedSender.fix_tape`,
  `fix_vector_tape`), which gives advantage domination only.

### A.3 Four-way chain (what exists)

All in namespace `QromOT.BatchOT.Grouped.Lattice` unless noted. Printed types:

```lean
gaussian_reduction : ∀ (k : ℕ) {Sid : Type} [DecidableEq Sid] [Fintype Sid] (E : (shape k).Encoding Sid) (sid : Sid),
  2 ≤ k → ∀ {AQ AR : Type} {LA : ℕ → AQ → Type} (A : E.RealAdv sid AQ AR LA),
    ∃ sim, sim = E.simulator sid (enc k) (key k) A ∧
      ∀ (C : Finset (Fin 2)) (Z : E.Caller sid C AQ AR LA) (t : ℕ) (z : List Bool) (Q : ℕ) (c : ℝ), 0 < c →
        have ctx := Global.AuthenticatedAbsorb.joint A C Z;
        OracleComp.IsCostBounded (E.count (ctx.Reg t)) (ctx.prog t z) Q →
          |((GlobalPort.exec E.setup (E.real sid (enc k) (key k)) A C Z t z) true).toReal -
           ((GlobalPort.exec E.setup (E.ideal sid) sim C Z t z) true).toReal| ≤
            gaussianLoss k E sid (ctx.prog t z) (ctx.init t z) C Q c

gaussian_execution : ∀ {Sid AQ AR : Type} [DecidableEq Sid] [Fintype Sid] {LA : ℕ → AQ → Type}
  (E : (k : ℕ) → (shape k).Encoding Sid) (sid : ℕ → Sid) (A : (k : ℕ) → (E k).RealAdv (sid k) AQ AR LA),
  QuantumAdviceDecisionLWE FS.Growing.n FS.Growing.samples FS.Growing.width FS.Growing.Regev.gaussianNoise →
    ∃ sim, (∀ k, sim k = (E k).simulator (sid k) (enc k) (key k) (A k)) ∧
      ∀ (C : ℕ → Finset (Fin 2)) (Z : (k : ℕ) → (E k).Caller (sid k) (C k) AQ AR LA) (z : ℕ → List Bool) (q : ℕ → ℕ),
        PolynomiallyBounded q →
        (∀ k, OracleComp.IsCostBounded ((E k).count ((joint (A k) (C k) (Z k)).Reg k))
                ((joint (A k) (C k) (Z k)).prog k (z k)) (q k)) →
        TestTime (actualTests E sid A C Z z) →
          Negligible fun k => |(exec (E k).setup ((E k).real (sid k) (enc k) (key k)) (A k) (C k) (Z k) k (z k) true).toReal -
                               (exec (E k).setup ((E k).ideal (sid k)) (sim k) (C k) (Z k) k (z k) true).toReal|.toNNReal

def actualTests E sid A C Z z : TestList := fun k =>
  have ctx := Global.AuthenticatedAbsorb.joint (A k) (C k) (Z k);
  keyTests k (E k) (sid k) (ctx.prog k (z k)) (ctx.init k (z k)) (C k)

def TestTime (L : TestList) : Prop :=
  ∀ i : Fin 3, Implemented fun k => wordTest k (slotTest L ↑i k) (context k (slotTest L ↑i k))

def Implemented (g : ℕ → List Bool → Game) : Prop :=
  ∃ a T z, IsQPTWithAdvice a encBool T ∧ (PolynomiallyBounded fun k => (z k).length) ∧
    ∀ k x, g k x = T k (encProd encBits encBits (z k, x))

def slotTest (L : TestList) (i k : ℕ) : Switch.Test (shape k) := (L k)[i]?.getD fun x => PMF.pure false
def charge k (f : Switch.Test (shape k)) : ℝ := ↑(n k) * (↑(sampling k) + ↑(gaussianAdv k (wordTest k f (context k f))))
def wordTest k f (c : Context k) (x : List Bool) : Game := f (assemble k (Function.update c.2 c.1 (unpack k x)))
def gaussianAdv k g : NNReal :=
  Game.advantage ((LWE.realEnsemble n samples width gaussianNoise k).bind g) ((LWE.uniformEnsemble n samples width k).bind g)
abbrev Context k := Fin (n k) × ColumnRows k
assemble : (k : ℕ) → ColumnRows k → Switch.Challenge (shape k)

column_bound : ∀ k (f : Switch.Test (shape k)), ∃ c,
  Switch.advantage (key k) f ≤ ↑(n k) * (↑(sampling k) + ↑(gaussianAdv k (wordTest k f c)))
tests_small : QuantumAdviceDecisionLWE n samples width gaussianNoise → ∀ L : TestList,
  (∀ k, (L k).length ≤ 3) → TestTime L → Small fun k => (List.map (charge k) (L k)).sum
residual_small : ∀ (C : ℕ → Finset (Fin 2)) {q}, PolynomiallyBounded q → Small fun k => residual k (C k) (q k) (cutoff k)
```

`#print axioms gaussian_execution` gives `[propext, Classical.choice, Quot.sound]`.

Structure of the four-way development (files in `QromOT/Grouped/`):

| Layer | Declarations | Files |
|---|---|---|
| Shape and oracle | `Shape`, `Shape.four`, `Purpose` (12 kinds: matrix, shared, inner, outer, pad, check, tweak, tag, output, first, bind, challenge), `Address := Σ d, Input d`, `Value`, `Table`, `Encoding {address : BitCode (Sid × S.Address), width, answer}` | `Shape.lean`, `Address.lean`, `Cells.lean`, `Native.lean` |
| Machines | `E.setup`, `E.real`, `E.ideal`, `E.read`, `E.count`, `party`, `network`, `senderStep`, `receiverStep` | `Native.lean`, `Protocol.lean`, `Schedule.lean`, `Globals.lean`, `World.lean` |
| Code layer | `S.Code := ProbOracleComp S.Value`, `Reads.*` programs with `Returns` lemmas (`gather`, `check`, `allLabels`, `inspect`, ...) | `Reads.lean`, `Check.lean`, `Reply.lean`, `Wire.lean`, `Inspect.lean`, `SimReads.lean`, `Action.lean` |
| Simulator | `Sim.single/honest/init`, `E.controller`, `E.simulator := compSim A controller`, `E.paired` | `Controller.lean`, `Simulator.lean` |
| Games | `Model`, `kernel`, `play`, `plainReal`, `Base`, `fresh`, `Switch.{Test, View, challenge, test, hybrid, mix, initial}`, `program` | `RealRun.lean`, `FirstGame.lean`, `FirstSwitch.lean`, `FirstBank.lean`, `FirstPMF.lean` |
| Tests | `senderView`, `honestView`, `keyTests`, `honestTest`, `senderTests` | `KeyTest.lean`, `BothHonest.lean` |
| Lattice instance | `batch k`, `shape k`, `enc`, `key`, `Context`, `assemble`, `wordTest`, `gaussianAdv`, `column_bound`, `context`, `charge`, `Implemented`, `TestTime`, `slotTest`, `tests_small`, `residual_small`, `gaussianLoss`, `residual` | `Lattice{Params,Key,Advice,Charge,Execution,Global}.lean` |
| Locality | `local_compile` (`TableLocal`) | `SceneLocal.lean` |

Test count and shape (matches handoff): at most three tests per `k`; three for corrupt sender
(`C = {0}`), two for both honest (`C = ∅`), none when the receiver is corrupt; missing slots are
the constant-false dummy.

- Sender slot: `Switch.test (key k) (E.senderView sid enc key Y ρ a) B a'`. It samples a uniform
  `S.Table`, columns and coins, reprograms the table (`Switch.initial` via `program k u T (permute …)`),
  patches `n k` matrix cells (`matrices.write T C.1`), then runs `E.play (plainReal sid {0} S)`
  against the linked caller.
- Honest slot: `honestTest k E sid Y ρ fake`. Different normal form (`observeBook`, `showBook`,
  `story`, a `fake` flag). It needs its own reduction machine; the handoff treats "the column
  tests" as one item.
- `senderTests` is ordered by `Finset.toList` (proof-side only). Prove the sender slot for an
  arbitrary branch `a` and hybrid set `B`, so the order never matters.

Parameters: `n k = k + 1`, `width`, `samples`, `keySize`, `aSize`, `kcSize`,
`label k = tail k + 1` (via binary `rows k = n k + k`), grouped `rawRows = n k + n k`, `count`,
`patterns`, `digestSize`, `answerSize`.

## B. Verification of the handoff and gap analysis

### B.1 Handoff claims checked against code

| Claim | Verdict |
|---|---|
| Starting declarations (`gaussian_reduction`, `gaussian_execution`, `actualTests`, `TestTime`, `column_bound`, `context`, `charge`, `paired`) exist as described | Correct |
| 3 / 2 / 0 tests, dummy slot constant false | Correct |
| `charge = n k * (sampling + gaussianAdv)` | Correct |
| `context` is chosen by `Classical.choice` from `column_bound`; `context_bits`, `context_polynomial` bound its code | Correct. Consequence: the context can only enter as non-uniform advice `z k`. |
| `rematrix_ppt`, `rekey_ppt` are reusable for the challenge evaluator | Correct (`QromOT/Regev/Unpack.lean`); they are stated for `FS.Growing` parameters, which the grouped instance shares. |
| The `BitCode.rank` example shows an encoding exists | Correct but only existence (also `Encoding.finite` in `Resolve.lean`). No polynomial-time encoding exists anywhere. |
| `AQ`/`AR` fixed-versus-dependent mismatch | Real. Resolution is trivial: see B.2. The handoff presents it as an open design problem. |
| `Implemented` is the obligation for tests | Stale in spirit. Exact equality is stronger than the binary method delivers; see B.3. |
| "Reuse the seeded backend" | Partly. The generic engine transfers; the binary-specific instantiation does not; see B.4. |
| Only `context` uses choice | **Wrong.** Executable definitions use choice-ordered enumerations; see B.5. |
| Acceptance commands and module counts | Correct. |

### B.2 `AQ`/`AR` mismatch

CSLib's boundary has `AQ AR : ℕ → Type`, `LA : (k : ℕ) → ℕ → AQ k → Type`; `gaussian_execution`
fixes `{AQ AR : Type}`. `gaussian_reduction` is per `k`, so instantiate it at `AQ k`, `AR k`,
`LA k`. Appendix A `run_bound` does this in three lines, after two `rfl` examples showing that
`Computational.Global.run` on the new families is `GlobalPort.exec` on `E.real`/`E.ideal`.
`tests_small` cannot be reused as stated (it needs `TestTime`, and its helper `first_three` is
private); `close_of_tests` re-proves the three-slot sum inline against `Reduces`. CSLib fixes the
corruption set `C` per tester, so `C : ℕ → Finset (Fin 2)` generality is not needed.
Cost: zero further work. Alternative (generalize `gaussian_execution`) would edit audited files
for no benefit.

### B.3 Is `Implemented` achievable?

In principle yes: for a fixed challenge the test is a finite computation, the word program may
sample, and a pointwise seeded-oracle equality exists generically. In practice three things make
exact equality expensive:

1. The test samples a uniform `S.Table` (exponential size). A word test must replace it by a
   seeded `2q`-wise independent table; equality then holds only as an equality of output
   distributions for runs making at most `q` reads, proved per challenge
   (`FSSeededOracles.seeded_run_dep`, `PacketHashAdaptive.seeded_run`). That is fine.
2. The binary proof stops at closeness plus tape fixing. Any sampler with nonzero error, and any
   derandomized tape, breaks exact equality.
3. `Implemented` quantifies over every word `x`, including malformed ones; the word test must
   agree with `unpack` on those too.

Recommendation: prove

```lean
def Reduces (g : ℕ → List Bool → Game) : Prop :=
  ∃ (a : QuantumAdvice) (T : ℕ → List Bool → Game) (z : ℕ → List Bool) (ε : ℕ → NNReal),
    IsQPTWithAdvice a encBool T ∧ PolynomiallyBounded (fun k => (z k).length) ∧ Negligible ε ∧
    ∀ k, gaussianAdv k (g k) ≤ gaussianAdv k (fun x => T k (encProd encBits encBits (z k, x))) + ε k
```

`Implemented.reduces`, `charge_negligible'` (LWE step from `Reduces`) and `Reduces.of_mixture`
(tape mixtures, loss `ε + ε`) are proved in Appendix A. No existing file changes. `TestTime` and
`gaussian_execution` then become unused by the final theorem (they remain true and harmless).

### B.4 Seeded backend transfer

Transfers as is (parameter-generic):
`QromOT/Security/FiatShamir/FSSeededOracles.lean` (`RunWithin`, `seededRO_within`,
`seededRO_within_dep`, `polyRO_within`, `sigmaRO_within`, `FoolsLocal`, `seeded_run_dep`,
`TableLocal`), `PacketHashAdaptive.lean` (`seeded_run`, `run_reinit_of_fools`,
`HandlerTableLocal`), `Efficiency/Oracle/Hash/{Binary,Horner,Coherent,Dispatch,Overlay,QueryAddress,ReplayFrame}`,
`Efficiency/Oracle/Gate/{Basic,Clean,Run,Dispatch,Guard,Time,Uniform,Adaptive,Words}`,
`Efficiency/Execution/{FixTape,WordClock,JointCost,GlobalAbsorb,GlobalComp,GlobalLiftCertificate}`.

Templates only (fixed to the binary layout or `FS.Growing.params`):
`Efficiency/Oracle/Hash/NativeBank.lean`, `Native*`, `Banks`, `Foreign/*`,
`Efficiency/Execution/Close.lean`, `Regev/Oracle/*`, `Regev/Sampling/*`.

Four-way specifics the seeded argument must handle:

- twelve purposes with different input and answer types (one seeded polynomial per purpose, or one
  over a common padded address word);
- `E.count` counts caller reads only; internal honest reads are extra, so the independence degree
  must cover `Q + activations * reads-per-activation + patch reads`;
- reprogramming (`program`, masked pad oracle) and the `n k` matrix patches become an overlay
  (write log of size at most `T * T`) on top of the seeded table;
- `local_compile` (`SceneLocal.lean`) already gives `TableLocal` for the scene, which is the
  hypothesis `seeded_run_dep` wants. This is the main piece of real reuse the handoff did not
  call out.

### B.5 New finding: choice-ordered enumerations in executable code

```
QromOT/Grouped/Reads.lean:60    gather:  vector (Fintype.card ι) (fun i => f ((Fintype.equivFin ι).symm i))
QromOT/Grouped/BankWrite.lean:22 writes := A.assignments v Finset.univ.toList      (used by Controller.lean:76)
QromOT/Grouped/Extract.lean:88   extract := ((candidates c anchor).toList.argmax (score c anchor)).getD 0
QromOT/Grouped/Native.lean:61    read returns Function.invFun (E.answer x) ...     (also Action.lean:101, Mount.lean:25)
```

`Fintype.equivFin` and `Finset.toList` are noncomputable and their order is unspecified.
`gather` is used by the honest protocol (`Check`, `Reply`, `Wire`) and the simulator
(`Inspect`, `SimReads`), so the *order of oracle queries* of the honest machine is unspecified;
`writes` fixes the order of the simulator's programming calls; `extract` breaks ties in an
unspecified order, so the simulator's *output* is unspecified on ties. As I read
`DepQPTCertificate.handle` (`IsOraclePPTOn` of the handler as an oracle computation), a uniform
word program must reproduce these exactly, which is impossible for an unspecified order.
`invFun (E.answer x)` is harmless provided the concrete `answer` is injective with a
polynomial-time left inverse (`Function.leftInverse_invFun`).
`TailQuantum.best` (`Classical.choose`) is analysis-side only.

Resolution (package D0): replace the three enumerations by canonical ones (an explicit
`ι ≃ Fin m` argument or a list built from `List.finRange`). The existing lemmas
(`gather_returns`, `score_le_extract`, `candidate_count`, write lemmas) use only membership,
`Nodup` and `Returns`, so the edit should be small, but it touches audited files and forces a
full rebuild. It must land before the certificates (L2, L3) start in earnest. Workers must
confirm the reading of `IsOraclePPTOn` first; if handler equality is only up to something
coarser, D0 shrinks to `extract`.

### B.6 Obligations between here and the public theorem

After the spine (Appendix A) the theorem follows from `emulates_of_tests` plus an honest
certificate. Remaining obligations:

| Id | Obligation | Binary files to adapt | Four-way difference | Size / difficulty |
|---|---|---|---|---|
| L1a | Polynomial-time `BitCode`s for `Sid × Address` (12 purposes) and answers; `encoding k : (shape k).Encoding Sid`; size lemmas for `rawRows`, `count`, `patterns`, `digestSize`, `answerSize` | `Efficiency/Cost/BitCode.lean`, `Regev/Shape.lean` (`bitsCode`, `gridCode`, `extend`), `Regev/Sizes.lean`, `Global/Oracle/GlobalLayout.lean` | Four branch labels, two ciphertext heads, masked pad purpose, grouped dimensions; twelve purposes instead of the binary bank layout | 2k to 3k lines, routine |
| L1b | Setup port presentation (`SetupPort encoding`): codec, `UniformNormalization`, `HasLendCard`, `cardCost`, reply cap | `Efficiency/Setup/Deployment.lean` (`CertifiedSetupWords`) | Request is `Request (shape k).Value` over the new encoding | 1k to 2k, routine |
| L1c | Party, raw and routed network presentations for `Schedule`/`Option Message` (real) and `Sim.Back`/`Sim.Reply`/`Sim.BackL` (ideal); normalization, lend cards, three reply caps (`fits`, `fitsI`, `fitsP`) | `Efficiency/Network/{Ports,Ideal}.lean`, `PartyUniformCodec.lean` | Inputs are `k + 1` slots of four-way choices; messages carry two heads per slot | 2k to 4k, routine but wide |
| L2 | Honest `DepQPTCertificate` for `bindTarget ((real …).protocol k)` | `Efficiency/Honest/*` (10.6k), `HonestQPTFamily.certificate`, `OneReadImpl.lean` (`Code`), `Regev/Encoding/Kernel`, `Regev/Sampling/Coeff*` | Certify `E.real` directly; samplers for `receiverCoins`/`senderCoins` must be exact; state is the `Scratch` register plus schedule state; needs D0 | 8k to 14k, hard, long |
| L3 | Controller `DepQPTCertificate` (for `routeAccess (controller …)`) and encoded-state bound `bounded` | `Efficiency/Simulator/*` (16.7k), `CertifiedGlobalComp.certificate` (attachment, already used in the spine) | Extraction scans `|G|*|A|*|I|` candidates with product scores; simulator programs the masked pad oracle; needs D0 | 8k to 14k, hard, long |
| L4a | `reduces_const` (dummy slot) | any trivial `IsQPTWithAdvice` instance | none | 100 to 300, easy |
| L4b | Context codec and polynomial-time evaluator of `assemble k (Function.update c.2 c.1 (unpack k x))` (handoff first milestone, steps 1 and 2) | `Regev/Unpack.lean` (`rematrix_ppt`, `rekey_ppt`), `LatticeAdvice.lean` (`context_bits`, `context_polynomial`) | `Function.update` at a row index over `n k` row pairs; needs a `Switch.Challenge` word code | 1k to 2k, moderate |
| L4c | Seeded-table mathematics for the sender view and for the honest view: pointwise output equality with a `d`-wise independent table for the right degree | `FSSeededOracles.lean`, `PacketHashAdaptive.lean`, `Execution/Tests.lean`, `Close.lean` | Twelve purposes, reprogramming overlay, internal reads uncounted by `E.count` | 3k to 5k, hard |
| L4d | Reduction machine for a sender slot (`sender_slot_reduces`): word program simulating setup, both honest parties and the linked caller on the seeded table with the challenge patched in; `IsQPTWithAdvice`; closeness | `Efficiency/Reduction/*` (10k), `hosted_qpt`, `IsQPTWithAdvice.linkInput` (`AuxLink.lean`), spine `caller_budget` | Reuses the L2 programs for the honest receiver; arbitrary `(a, B)` passed as advice | 4k to 7k, hard |
| L4e | Same for an honest slot (`honest_slot_reduces`) | as L4d | Both parties honest; `story`/`showBook` normal form; `fake` flag | 3k to 5k, hard |
| L4f | `slots_reduce`: case split on `C` and slot index | none | bookkeeping over `keyTests` | 200 to 500, easy |

Cost reducer worth doing first: one shared compiler from the `S.Code` primitives (`Reads.*`) to
word oracle programs with `IsOraclePPTOn` certificates, used by L2, L3 and L4d/e. The honest
machine, the controller and the reduction machine all run the same `Reads` programs.

## C. Proposed statements

All of the following elaborate (Appendix A; stubs marked `sorry` there).

### C.1 Public theorem

```lean
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

def encoding (k : ℕ) : (shape k).Encoding Sid
def setupPort : SetupPort (encoding (Sid := Sid))
def partyPort : PartyPort
def rawReal : RawPort realNetwork
def rawIdeal : RawPort idealNetwork
def routedReal : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (shape k).Schedule)
    (RoutedNetR (OTOutput (batch k).Output) (Option (shape k).Message)))
def routedIdeal : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (Sim.Back (shape k)))
    (RoutedNetR (OTOutput (batch k).Output) Sim.Reply))

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

theorem gaussian_global_four_way_ot
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise) :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
        ((real encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
      (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
      (DepWordInterface.lendSum partyPort.lend rawReal.lend)) ∧
    Computational.Global.EmulatesOn (setup encoding sid setupPort)
      (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal)
      (target encoding sid setupPort (LA := LA) external partyPort rawIdeal routedIdeal)
      (real encoding sid setupPort (LA := LA) external partyPort)
      (ideal encoding sid setupPort (LA := LA) external partyPort)

open Global.RegevInstance (ControlLend control) in
theorem _root_.QromOT.regev_realizes_four_way_ot
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise) :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
        ((real encoding sid setupPort (LA := ControlLend) control partyPort).protocol k) k C)
      (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
      (DepWordInterface.lendSum partyPort.lend rawReal.lend)) ∧
    Computational.Global.EmulatesOn (setup encoding sid setupPort)
      (source encoding sid setupPort (LA := ControlLend) control partyPort rawReal routedReal)
      (target encoding sid setupPort (LA := ControlLend) control partyPort rawIdeal routedIdeal)
      (real encoding sid setupPort (LA := ControlLend) control partyPort)
      (ideal encoding sid setupPort (LA := ControlLend) control partyPort) :=
  gaussian_global_four_way_ot sid (LA := ControlLend) control n_ppt.polynomiallyBounded
    (fun _ _ _ => le_of_eq List.length_ofFn) hard
```

`source` and `target` are `Profile.all`. `real` has `protocol k := (E k).real sid (enc k) (key k)`
(the abstract machine, not a sampled-tape variant; see Q3). The second theorem is already proved
from the first in Appendix A.

### C.2 Spine definitions (parametric in the encoding and ports; all compile)

`SetupPort`, `deployment`, `setup`, `PartyPort`, `boundary`, `realNetwork`, `idealNetwork`,
`real`, `ideal`, `realRouted`, `idealRouted`, `source`, `target`, `simulator`, `tests`: exact
text in Appendix A.

### C.3 Interface lemmas

Proved in Appendix A (do not reassign): `run_bound`, `Implemented.reduces`, `charge_negligible'`,
`simulator_eligible`, `carry`, `caller_budget`, `close_of_tests`, `emulates_of_tests`,
`Reduces.of_mixture`.

To be proved by workers (exact, elaborated statements in Appendix A):

```lean
theorem reduces_const (c : ∀ k, Context k) :
    Reduces (fun k => wordTest k (fun _ => PMF.pure false) (c k))

theorem sender_slot_reduces (A) (hA : (source E sid port external party raw rwords).Eligible A)
    (Z : Tester (deployment E sid port) (boundary external party) {0})
    (hZ : (source …).Tests A {0} Z) (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (a : ∀ k, (shape k).A) (B : ∀ k, Finset (shape k).A) (c : ∀ k, Context k) :
    Reduces (fun k =>
      let ctx := Global.AuthenticatedAbsorb.joint (A k) {0} (Z k)
      wordTest k (Switch.test (key k)
        ((E k).senderView sid (enc k) (key k) (ctx k (z k)) (ctx.init k (z k)) ((shape k).bits.symm 0))
        (B k) (a k)) (c k))

theorem honest_slot_reduces (A) (hA) (Z : Tester … ∅) (hZ) (z) (hz) (fake : Bool) (c : ∀ k, Context k) :
    Reduces (fun k =>
      let ctx := Global.AuthenticatedAbsorb.joint (A k) ∅ (Z k)
      wordTest k (honestTest k (E k) sid (ctx k (z k)) (ctx.init k (z k)) fake) (c k))

theorem slots_reduce (A) (hA) (C : Finset (Fin 2)) (Z : Tester … C) (hZ) (z) (hz) (i : Fin 3) :
    Reduces (fun k => wordTest k (slotTest (tests E sid port external party A C Z z) i k)
      (context k (slotTest (tests E sid port external party A C Z z) i k)))
```

Caveat on `sender_slot_reduces`: the view argument `(shape k).bits.symm 0` and the exact
parametrization by `(a, B)` were chosen to match `keyTests`/`senderTests` as I read
`KeyTest.lean` and `FirstGame.lean:110`; the owner of `slots_reduce` (L4f) is the first consumer
and must confirm or adjust the statement in the first hour, before L4d invests in it.
`sender_slot_reduces` and `honest_slot_reduces` are stated for a general encoding `E` and general
ports; they will additionally need the concrete-port hypotheses consumed by `caller_budget`
(normalization, lend cards, caps) or be specialised to `FourWay.encoding`. Specialising is simpler.

Leaf certificates (hypotheses of `emulates_of_tests`, to be discharged for the concrete instance):

```lean
-- L2
theorem honest_certificate : Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
    ((real encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
  setupPort.words (partyPort.words.sum rawReal.words) setupPort.lend
  (DepWordInterface.lendSum partyPort.lend rawReal.lend))

-- L3
def controller_certificate : DepQPTCertificate
    (fun k C => (Quantum.GlobalPort.routeAccess ((encoding k).controller sid (enc k) (key k))) k C)
    ((idealRouted external partyPort rawIdeal routedIdeal).words.sum setupPort.words)
    (realRouted external partyPort rawReal routedReal).words
    (lendSum (idealRouted …).lend setupPort.lend) (realRouted …).lend
theorem controller_bounded : ∃ size, PolyBounded (fun p => (encPPTParam 2 p).length) size ∧
    ∀ p st, ((controller_certificate.codec p.secParam p.corrupted).enc st).length ≤ size p

-- L1
theorem setup_norm : setupPort.words.UniformNormalization
theorem setup_card : HasLendCard 2 setupPort.words setupPort.card
theorem setup_cardCost : ComputableInPolyTime (fun x : PPTParam 2 × (setupPort.words.Channel × List Bool) =>
    setupPort.card x.1.secParam (setupPort.words.decodeQuery x.1.secParam x.2.1 x.2.2))
    (encProd (encPPTParam 2) (encProd (encFinite setupPort.words.Channel) encBits)) encUnary
theorem party_norm : partyPort.words.UniformNormalization
theorem party_card : HasLendCard 2 partyPort.words partyPort.card
theorem exports_fit / imports_fit / routed_fit   -- the three reply caps `fits`, `fitsI`, `fitsP` of `emulates_of_tests`
```

The L1 to L3 statements above are transcriptions of the hypotheses of `emulates_of_tests` and
`simulator_eligible` at the concrete instance; those hypotheses elaborate in Appendix A, the
specialised transcriptions here were not separately elaborated.

L4b (handoff milestone), shape only, not elaborated; the owner fixes names:

```lean
def challengeWord (k : ℕ) : Switch.Challenge (shape k) → List Bool          -- injective, poly length
def contextWord (k : ℕ) : Context k → List Bool                              -- poly length (context_polynomial)
theorem assemble_ppt : ∃ f : PPTParam 0 × List Bool → List Bool, IsPPTOn/ComputableInPolyTime f ∧
  ∀ k (c : Context k) (x : List Bool),
    f (k, encProd encBits encBits (contextWord k c, x)) =
      challengeWord k (assemble k (Function.update c.2 c.1 (unpack k x)))
```

## D. Work packages

New code goes in `lean/QromOT/Grouped/Certified/` (namespace
`QromOT.BatchOT.Grouped.Lattice.Certified`, concrete instance in `…Lattice.FourWay`). Workers add
files only; the single exception is D0. Every package's acceptance check includes
`lake build <its modules>` with no `sorry` in its own files and `#print axioms` on its interface
lemmas giving only `propext`, `Classical.choice`, `Quot.sound` (plus `sorryAx` only through
declared upstream stubs). Nobody runs `lake update` or `lake clean`.

### D.1 DAG

```
S0 skeleton (integrator) ──┬─> W0 Reduces/Const ─────────────────────────────┐
                           ├─> W1 Sizes ──> W2 Codes ──┬─> W3 SetupPort ──┐   │
                           │                           └─> W4 Net ports ──┤   │
                           ├─> W5 Context evaluator ───────────────┐      │   │
                           ├─> W6 Slots (against stubs) ───────────┼──────┼───┤
                           ├─> W7 Seeded math: sender ─────────┐   │      │   │
                           ├─> W8 Seeded math: honest ───────┐ │   │      │   │
                           └─> D0 canonical enumerations ──┐ │ │   │      │   │
                                                           v │ │   │      v   │
                    X1 Code compiler (needs W2, D0) ──┬─> X2 Honest certificate (W3, W4)
                                                      ├─> X3 Controller certificate (W3, W4)
                                                      ├─> X4 Sender reduction machine (W5, W7, X2 programs)
                                                      └─> X5 Honest reduction machine (W5, W8, X2 programs)
                                                                         │
                                         F  final assembly (all) <───────┘
```

### D.2 Skeleton (integrator, before dispatch)

**S0.** Split Appendix A into files and commit them with the stubs as `sorry`:

- `Certified/Reduces.lean`: `Reduces`, `Implemented.reduces`, `charge_negligible'`, `Reduces.of_mixture`.
- `Certified/Family.lean`: `SetupPort` … `simulator`, `tests`, the two `rfl` examples, `run_bound`.
- `Certified/Budget.lean`: `simulator_eligible`, `carry`, `caller_budget`.
- `Certified/Close.lean`: `close_of_tests`, `emulates_of_tests`.
- Stub files owned by later packages, each containing only its interface statement with `sorry`:
  `Const.lean`, `Slots.lean`, `Sender/Main.lean`, `HonestSlot/Main.lean`, `Honest/Main.lean`, `Controller/Main.lean`, `Instance/*.lean`,
  `Theorem.lean` (the two public theorems).

Acceptance: `lake build QromOT.Grouped.Certified.Theorem` succeeds with only `sorry` warnings.
The options block at the top of Appendix A (`backward.isDefEq.respectTransparency false`,
`maxHeartbeats 1600000`, `synthInstance.maxSize 4096`) is required by the spine proofs.

### D.3 First wave (startable as soon as S0 is in)

| Pkg | Goal | Owns | Read / reuse | Interface | Pitfalls |
|---|---|---|---|---|---|
| **W0** | Dummy slot | `Certified/Const.lean` | `QPT/AdviceOutput.lean` (`IsQPTWithAdvice` for word tests) | `reduces_const` | `wordTest` of a constant test is constant; pick `ε = 0`, empty advice. Should take hours. Handoff milestone step 3. |
| **W1** | Polynomial bounds and unary-computability of all grouped sizes | `Certified/Sizes.lean` | `Regev/Sizes.lean` (`n_ppt`, …), `LatticeParams.lean` | `rawRows_ppt`, `count_ppt`, `patterns_ppt`, `digestSize_ppt`, `answerSize_ppt`, `label_ppt` in the style of `n_ppt` | `label k` goes through binary `rows k = n k + k`, grouped uses `rawRows = n k + n k`; do not conflate. Check that `answerSize k` really bounds pad and digest answers (unverified). |
| **W2** | Word codes for every type on a wire, and `encoding` | `Certified/Codes/{Address,Answer,Wire,Sim,Encoding}.lean` | `Efficiency/Cost/BitCode.lean`, `Regev/Shape.lean`, `PartyUniformCodec.lean` (`HasWidth`, `HasValidation`), `Global/Oracle/GlobalLayout.lean` (`Session.wire`) | `FourWay.encoding`; for each code: encode and decode polynomial-time, fixed width per `k`, invalid words decode to `none` | `Encoding.address : BitCode (Sid × S.Address)` over a sigma type with 12 cases; `answer x` must be injective with a polynomial-time left inverse because `E.read` uses `Function.invFun`. Splittable into two workers: (Address, Answer, Encoding) and (Wire, Sim). |
| **W5** | Handoff first milestone, steps 1 and 2: context word and evaluator | `Certified/Context.lean` | `Regev/Unpack.lean` (`rematrix_ppt`, `rekey_ppt`), `LatticeAdvice.lean`, `LatticeKey.lean` | `challengeWord`, `contextWord`, `assemble_ppt` (C.3, shape only) | `context` is noncomputable: only its *word* appears, as advice `z k`. Must agree with `unpack` on malformed `x`. |
| **W6** | Slot bookkeeping | `Certified/Slots.lean` | `KeyTest.lean`, `FirstGame.lean`, `BothHonest.lean`, `LatticeExecution.lean` (`slotTest`) | `slots_reduce` from `reduces_const`, `sender_slot_reduces`, `honest_slot_reduces` (used as stubs) | First consumer of the two slot statements: report within the first hour whether they match `keyTests` exactly (see caveat in C.3). `senderTests` order is `Finset.toList`: use membership, never an index computation. |
| **W7** | Seeded-table equality for the sender view | `Certified/Seeded/{Family,Sender}.lean` | `FSSeededOracles.lean`, `PacketHashAdaptive.lean`, `SceneLocal.lean` (`local_compile`), `FirstSwitch.lean`, `FirstBank.lean` | For every challenge and every caller with read bound `Q`: the output law of `Switch.test … (senderView …)` is unchanged when `𝒰 S.Table` is replaced by the seeded family of degree `d(Q, k)`; `d` polynomial | Internal honest reads are not counted by `E.count`; reprogramming and matrix patches happen after sampling the table; twelve purposes. Purely mathematical, no machine content, so it has no upstream dependency. |
| **W8** | Same for the honest view | `Certified/Seeded/Honest.lean` | as W7 plus `BothHonest.lean` | analogous statement for `honestTest` with `fake` | Owns nothing in `Seeded/Family.lean`; imports it from W7 (agree on the family definition on day one). |
| **D0** | Canonical enumerations (B.5) | edits `Reads.lean`, `BankWrite.lean`, `Extract.lean` and whatever breaks downstream | those files | unchanged statements; `gather`, `writes`, `extract` definitionally independent of `Fintype.equivFin`/`Finset.toList` | Only package allowed to edit existing files. First confirm B.5 against the definition of `IsOraclePPTOn`. Needs author approval (Q2). Acceptance is the full baseline: `lake build Checks QromOT.Grouped QromOT.Theorem` and `Verify.lean`. |

### D.4 Second wave

| Pkg | Goal | Owns | Needs | Interface | Pitfalls |
|---|---|---|---|---|---|
| **W3** | Setup port presentation | `Certified/Instance/Setup.lean` | W2 | `FourWay.setupPort`, `setup_norm`, `setup_card`, `setup_cardCost`, reply cap | Mirror `CertifiedSetupWords`; position type is `Position Sid 2`; invalid addresses are identity gates in `ProgrammableRO.resource`. |
| **W4** | Party, raw and routed ports for both networks | `Certified/Instance/{Party,RealNet,IdealNet}.lean` | W2 | `partyPort`, `rawReal`, `rawIdeal`, `routedReal`, `routedIdeal`, `party_norm`, `party_card`, the three caps | Honest certificate exports `party.words.sum raw.words` with `lendSum party.lend raw.lend` (not the routed words); routed ports are built with `RoutedPort.withLending`. Splittable real/ideal. |
| **X1** | Compiler from `S.Code` primitives to word oracle programs | `Certified/Compile/*.lean` | W2, D0 | For each `Reads.*` primitive and for `E.read`: an `IsOraclePPTOn` certificate against the setup words; closure under `bind`, `gather`, `vector` | Use the `IsOraclePPTOn.*` combinators (`seq`, `bind_pair`, `foldlM_of_bounded_growth`, `simulate_remapQuery`, `memoize`). Reuse `Regev/Encoding/Kernel` key/enc/dec programs only after checking they do not hard-wire the binary row count. One file per primitive group (start/keygen, reply, check, payload/finish, simulator reads) so several workers can share it. |

### D.5 Third wave

| Pkg | Goal | Owns | Needs | Interface |
|---|---|---|---|---|
| **X2** | Honest certificate | `Certified/Honest/*.lean` | X1, W3, W4 | `honest_certificate` (C.3). Includes exact samplers for sender and receiver coins. |
| **X3** | Controller certificate and state bound | `Certified/Controller/*.lean` | X1, W3, W4 | `controller_certificate`, `controller_bounded` (C.3). |
| **X4** | Sender reduction machine | `Certified/Sender/*.lean` | W5, W7, X1 (and X2's party programs), spine `caller_budget` | `sender_slot_reduces`. Structure: definition, per-challenge correctness against W7, `IsQPTWithAdvice` certificate (`hosted_qpt`, `linkInput`), tape fixing via `Reduces.of_mixture`. |
| **X5** | Honest reduction machine | `Certified/HonestSlot/*.lean` | W5, W8, X1, X2 programs | `honest_slot_reduces`. |

### D.6 Final

**F** (integrator): prove `gaussian_global_four_way_ot` from `emulates_of_tests`,
`honest_certificate`, `controller_certificate`, `controller_bounded`, `slots_reduce` and the L1
facts; add the public re-export; then, and only then, edit `Verify.lean`, `Checks.lean`,
`README.md`, `FOUR-WAY-QPT.md`. Acceptance: the two baseline commands plus
`#print axioms QromOT.regev_realizes_four_way_ot` = `[propext, Classical.choice, Quot.sound]`.

### D.7 Audit rules for returning work

- No `sorry`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, or new `opaque` in owned files.
- Interface statements unchanged character for character unless a change was agreed; any change to
  a statement in C must come back to the auditor, not be made silently.
- No edits outside owned paths (check with `git diff --stat` against the dispatch commit).
- No weakening by instantiation: `Sid` stays general, `external` stays general in
  `gaussian_global_four_way_ot`, profiles stay `Profile.all`.

## E. Risks, dead ends, questions

### Risks

1. **Size.** L2, L3 and L4d/e are each comparable to a binary subtree of 10k+ lines. The compiler
   X1 is the main lever; if it is skipped the three will triplicate work.
2. **Choice-ordered enumerations (B.5).** If D0 is not approved, the honest and controller
   certificates may be unprovable as stated.
3. **Exact sampling in `E.real`.** The binary theorem certifies a sampled-tape protocol. The
   four-way target certifies `E.real` itself, so every draw inside it must be reproduced exactly
   by a word program. The coin types look bit-vector-like and the binary Regev sampling errors are
   zero, but nobody has checked each draw in `receiverCoins`, `senderCoins` and `Sim.init`.
   If one is not exactly samplable, the public statement must change to an explicit sampled
   variant plus a bridging error (as in binary `explicitReal`).
4. **Seeded degree accounting.** `E.count` ignores internal reads; a wrong degree bound surfaces
   only at the end of X4/X5. W7/W8 must state the degree explicitly.
5. **Statement drift in the slot lemmas.** See the caveat in C.3; W6 validates early.
6. **Elaboration cost.** The spine needs raised heartbeats and `respectTransparency false`;
   dependent ports make unification fragile (`CertifiedGlobalComp.certificate` needs `N`, `M`
   given explicitly; identical-looking `match` cost functions are distinct matchers).
7. **Items reported by exploration that I did not verify by reading the bodies:**
   `IsKWiseIndependentHash`, `HandlerTableLocal`, `hosted_qpt`, `honest_mixture`; whether
   `Regev/Encoding/Kernel` is independent of the binary row layout; `nativeSetup` versus the CSLib
   resource; whether `answerSize k` covers pad and digest answers.

### Possible dead ends

- Proving `TestTime`/`Implemented` literally (exact equality for all words): avoid.
- Generalizing `gaussian_execution` to dependent `AQ`/`AR`: unnecessary.
- Reusing `NativeBank.lean`, `Close.lean` or `Regev/Sampling/Assembly.lean` directly: they are
  tied to the binary layout; use them as templates.
- A reduction machine that calls the abstract `E.real` rather than the compiled word programs:
  it cannot be certified.

### Questions for the author

- **Q1.** Is `Reduces` (advantage domination with negligible slack) acceptable in place of
  `Implemented`/`TestTime`? The public theorem is unaffected; `TestTime` and `gaussian_execution`
  would be bypassed, not used.
- **Q2.** May one package edit `Reads.lean`, `BankWrite.lean` and `Extract.lean` to make
  `gather`, `writes` and `extract` use canonical enumerations (B.5)? Or was the unspecified order
  intended, with a different certification route in mind?
- **Q3.** Should the public theorem be about `E.real` directly (C.1), or about an explicit
  sampled-tape family as in the binary theorem?
- **Q4.** Naming and placement: `QromOT.regev_realizes_four_way_ot`,
  `gaussian_global_four_way_ot`, directory `QromOT/Grouped/Certified/`, reuse of
  `Global.RegevInstance.{ControlLend, control}` and `Global.Session Sid` for the concrete instance.
- **Q5.** Who edits `Verify.lean`, `Checks.lean` and the READMEs, and may the pinned counts change
  only at the final integration?
- **Q6.** Is there a preferred concrete address layout for the twelve purposes (for example to
  match the experimental Fiat-Shamir batch implementation of `9c46e3a`), or is any
  polynomial-time code acceptable?

## Appendix A. Verified spine

The file below elaborates at `810f975` with `lake env lean` from `lean/`. Declarations ending in
`:= sorry` are the stubs listed in C; everything else is proved, and `#print axioms` on
`simulator_eligible`, `carry`, `caller_budget`, `close_of_tests`, `emulates_of_tests`,
`Reduces.of_mixture` reports only `propext`, `Classical.choice`, `Quot.sound`. The proof of
`regev_realizes_four_way_ot` depends on `sorryAx` only through `gaussian_global_four_way_ot`
and the instance stubs.

```lean
import QromOT.Grouped
import QromOT.Theorem
import QromOT.Efficiency.Execution.GlobalComp
import QromOT.Efficiency.Execution.WordClock
import QromOT.Efficiency.Execution.GlobalAbsorb
import QromOT.Efficiency.Execution.GlobalLiftCertificate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Inside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (Request held)
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev
open scoped Classical NNReal
open Turing.MultiTapeTM

variable {Sid : Type} [Fintype Sid] [DecidableEq Sid]
  (E : ∀ k, (shape k).Encoding Sid) (sid : Sid)

/-- Word presentation of the stamped grouped setup port (package P-SETUP). -/
abbrev SetupPort := Presentation
    (fun k => Stamped (Position Sid 2) ((E k).setupL k))
    (fun k => Stamped (Position Sid 2) (setupR (shape k)))

variable (port : SetupPort E)

def deployment : Computational.Global.Deployment 2 where
  position _ := Position Sid 2
  held _ := held sid 2
  owner _ := Position.party
  query k := Request (shape k).Value
  reply k := setupR (shape k)
  lend k := (E k).setupL
  port := port

def setup : Computational.Global.Setup (deployment E sid port) := fun k => (E k).setup

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

abbrev PartyPort := Presentation (fun k => (fun (_ : ℕ) => LP (batch k)) k)
    (fun k => partySpec 2 (BatchInput (batch k)) (OTOutput (batch k).Output))

variable (party : PartyPort)

def boundary : Boundary 2 where
  input k := BatchInput (batch k)
  output k := OTOutput (batch k).Output
  query := AQ
  reply := AR
  partyLend k _ := LP (batch k)
  controlLend := LA
  party := party
  control := external

def realNetwork : Network where
  query k := (shape k).Schedule
  reply k := Option (shape k).Message
  lend _ _ _ := Empty

def idealNetwork : Network where
  query k := Sim.Back (shape k)
  reply _ := Sim.Reply
  lend k := Sim.BackL (shape k)

def real : Computational.Global.Family (deployment E sid port)
    (boundary (LA := LA) external party) realNetwork where
  reg k _ := (E k).Scratch
  protocol k := (E k).real sid (enc k) (key k)

def ideal : Computational.Global.Family (deployment E sid port)
    (boundary (LA := LA) external party) idealNetwork where
  reg _ _ := Empty
  protocol k := (E k).ideal sid

variable (raw : RawPort realNetwork) (iraw : RawPort idealNetwork)
  (rwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (shape k).Schedule)
    (RoutedNetR (OTOutput (batch k).Output) (Option (shape k).Message))))
  (iwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (Sim.Back (shape k)))
    (RoutedNetR (OTOutput (batch k).Output) Sim.Reply)))

abbrev realRouted : RoutedPort (boundary (LA := LA) external party) realNetwork :=
  RoutedPort.withLending (boundary (LA := LA) external party) raw rwords
abbrev idealRouted : RoutedPort (boundary (LA := LA) external party) idealNetwork :=
  RoutedPort.withLending (boundary (LA := LA) external party) iraw iwords

abbrev source := Computational.Global.Profile.all (d := deployment E sid port)
  (realRouted (LA := LA) external party raw rwords)
abbrev target := Computational.Global.Profile.all (d := deployment E sid port)
  (idealRouted (LA := LA) external party iraw iwords)

def simulator (A : Computational.Global.Adversary (deployment E sid port)
    (boundary (LA := LA) external party) realNetwork) :
    Computational.Global.Adversary (deployment E sid port)
    (boundary (LA := LA) external party) idealNetwork :=
  fun k => (E k).simulator sid (enc k) (key k) (A k)

theorem target_statement
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise) :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
        ((real E sid port (LA := LA) external party).protocol k) k C)
      port.words (party.words.sum raw.words) port.lend
      (DepWordInterface.lendSum party.lend raw.lend)) ∧
    Computational.Global.EmulatesOn (setup E sid port)
      (source E sid port (LA := LA) external party raw rwords)
      (target E sid port (LA := LA) external party iraw iwords)
      (real E sid port (LA := LA) external party) (ideal E sid port (LA := LA) external party) := sorry

#check @target_statement
example (A) (C) (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C) (k : ℕ) (z : List Bool) :
  Computational.Global.run (setup E sid port) (real E sid port (LA := LA) external party) A C Z k z
  = Quantum.GlobalPort.exec (E k).setup ((E k).real sid (enc k) (key k)) (A k) C (Z k) k z := rfl
example (A) (C) (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C) (k : ℕ) (z : List Bool) :
  Computational.Global.run (setup E sid port) (ideal E sid port (LA := LA) external party) (simulator E sid port external party A) C Z k z
  = Quantum.GlobalPort.exec (E k).setup ((E k).ideal sid) ((E k).simulator sid (enc k) (key k) (A k)) C (Z k) k z := rfl

/-- dependent-type version of actualTests -/
def tests (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork) (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (z : ℕ → List Bool) : TestList := fun k =>
  let ctx := Global.AuthenticatedAbsorb.joint (A k) C (Z k)
  keyTests k (E k) sid (ctx k (z k)) (ctx.init k (z k)) C

/-- pointwise reduction through the CSLib `run` -/
theorem run_bound (A) (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (z : ℕ → List Bool) (k : ℕ) (hk : 2 ≤ k) (Q : ℕ)
    (hq : OracleComp.IsCostBounded ((E k).count _)
      (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) Q) :
    |(Computational.Global.run (setup E sid port) (real E sid port (LA := LA) external party) A C Z k (z k) true).toReal -
     (Computational.Global.run (setup E sid port) (ideal E sid port (LA := LA) external party)
        (simulator E sid port external party A) C Z k (z k) true).toReal| ≤
      ((tests E sid port external party A C Z z k).map (charge k)).sum + residual k C Q (cutoff k) := by
  obtain ⟨_,rfl,hs⟩ := gaussian_reduction k (E k) sid hk (A k)
  exact hs C (Z k) k (z k) Q (cutoff k) (positive k) hq

/-- advantage-dominating replacement for `Implemented` -/
def Reduces (g : ℕ → List Bool → Game) : Prop :=
  ∃ (a : QuantumAdvice) (T : ℕ → List Bool → Game) (z : ℕ → List Bool) (ε : ℕ → NNReal),
    IsQPTWithAdvice a encBool T ∧ PolynomiallyBounded (fun k => (z k).length) ∧ Negligible ε ∧
    ∀ k, gaussianAdv k (g k) ≤ gaussianAdv k (fun x => T k (encProd encBits encBits (z k,x))) + ε k

theorem Implemented.reduces {g} (h : Implemented g) : Reduces g := by
  obtain ⟨a,T,z,hT,hz,hg⟩ := h
  refine ⟨a,T,z,0,hT,hz,negligible_zero,fun k => ?_⟩
  simp only [show g k = fun x => T k (encProd encBits encBits (z k,x)) from funext (hg k)]
  simp

theorem charge_negligible'
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise)
    (f : ∀ k, Switch.Test (shape k))
    (h : Reduces (fun k => wordTest k (f k) (context k (f k)))) :
    Negligible (fun k => (charge k (f k)).toNNReal) := by
  obtain ⟨a,T,z,ε,hT,hz,hε,hg⟩ := h
  have hsmall : Negligible (fun k => gaussianAdv k (wordTest k (f k) (context k (f k)))) :=
    negligible_of_le ((hard a T hT z hz).add hε) hg
  have hs : Negligible sampling :=
    FS.GaussianSampler.negligible_error.polynomiallyBounded_mul samples_ppt.polynomiallyBounded
  apply negligible_of_le ((hs.add_fun hsmall).polynomiallyBounded_mul n_ppt.polynomiallyBounded)
  intro k
  apply Real.toNNReal_le_iff_le_coe.mpr
  simp only [charge,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_add,le_refl]
#print axioms run_bound
#print axioms charge_negligible'

open DepWordInterface in
/-- W2-M: simulator eligibility from a controller certificate (generic attachment). -/
theorem simulator_eligible
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork)
    (hA : (source E sid port (LA := LA) external party raw rwords).Eligible A)
    (s : DepQPTCertificate (fun k C => (Quantum.GlobalPort.routeAccess
        ((E k).controller sid (enc k) (key k))) k C)
      ((idealRouted (LA := LA) external party iraw iwords).words.sum port.words)
      (realRouted (LA := LA) external party raw rwords).words
      (lendSum (idealRouted (LA := LA) external party iraw iwords).lend port.lend)
      (realRouted (LA := LA) external party raw rwords).lend)
    (norm : port.words.UniformNormalization)
    (cardCost : ComputableInPolyTime
      (fun x : PPTParam 2 × (port.words.Channel × List Bool) =>
        port.card x.1.secParam (port.words.decodeQuery x.1.secParam x.2.1 x.2.2))
      (encProd (encPPTParam 2) (encProd (encFinite port.words.Channel) encBits)) encUnary)
    (cap : Polynomial ℕ)
    (fits : ∀ k q r, (((realRouted (LA := LA) external party raw rwords).words.sum port.words).reply k q r).length ≤ cap.eval k)
    (size : PPTParam 2 → ℕ)
    (hsize : PolyBounded (fun p => (encPPTParam 2 p).length) size)
    (bounded : ∀ (p : PPTParam 2) (st : ((Quantum.GlobalPort.routeAccess
        ((E p.secParam).controller sid (enc p.secParam) (key p.secParam))) p.secParam p.corrupted).State),
      ((s.codec p.secParam p.corrupted).enc st).length ≤ size p) :
    (target E sid port (LA := LA) external party iraw iwords).Eligible
      (simulator E sid port external party A) := by
  obtain ⟨⟨a⟩,-⟩ := hA
  exact ⟨⟨QromOT.BatchOT.Global.CertifiedGlobalComp.certificate (d := deployment E sid port) (N := realNetwork) (M := idealNetwork) A
    (fun k => (E k).controller sid (enc k) (key k))
    (realRouted (LA := LA) external party raw rwords)
    (idealRouted (LA := LA) external party iraw iwords) a s norm cardCost cap fits size hsize bounded⟩, trivial⟩

theorem carry (A) (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (h : (source E sid port (LA := LA) external party raw rwords).Tests A C Z) :
    (target E sid port (LA := LA) external party iraw iwords).Tests
      (simulator E sid port external party A) C Z := ⟨h.1, trivial⟩

open DepWordInterface Computational.Global in
/-- W1-H: budgets of the linked caller. -/
theorem caller_budget
    (normP : party.words.UniformNormalization) (normG : port.words.UniformNormalization)
    (cardP : HasLendCard 2 party.words party.card) (cardG : HasLendCard 2 port.words port.card)
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (fits : ∀ k q r, ((exports (deployment E sid port)
      (boundary (LA := LA) external party)).reply k q r).length ≤ cap k)
    (fitsI : ∀ k q r, ((imports (source E sid port (LA := LA) external party raw rwords)).reply k q r).length ≤ cap k)
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork)
    (hA : (source E sid port (LA := LA) external party raw rwords).Eligible A)
    (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (hZ : (source E sid port (LA := LA) external party raw rwords).Tests A C Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length) :
    ∃ a : QuantumAdvice, (fixedCaller A Z z).IsQPTWithAdvice
        (imports (source E sid port (LA := LA) external party raw rwords))
        (lendSum (lendSum party.lend (realRouted (LA := LA) external party raw rwords).lend) port.lend)
        a.interleave ∧
      ∃ T : ℕ → ℕ, PolynomiallyBounded T ∧ ∀ k,
        OracleComp.IsCostBounded ((E k).count _)
          (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (T k) ∧
        OracleComp.IsCostBounded (portCost (fun _ => 1))
          (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (T k) := by
  have hlift : liftQPT (source E sid port (LA := LA) external party raw rwords) A :=
    QromOT.BatchOT.Global.CertifiedGlobalLift.isDepQPTFamily hA.1 normP normG cardP cardG
  obtain ⟨b,hb⟩ := hcap.exists_polynomial_le
  obtain ⟨a,ha⟩ := hZ.advised_absorption hlift z
    (cap_of_reply_polynomial A Z _ b (fun k q r => (fits k q r).trans (hb k).2))
  refine ⟨a,ha,?_⟩
  obtain ⟨T,hT,h⟩ := port_budget_of_advice ha hcap fitsI z hz
  refine ⟨T,hT,fun k => ⟨?_,?_⟩⟩
  · have key : ∀ cost, (∀ q, cost q ≤ 1) →
        (E k).count ((Global.AuthenticatedAbsorb.joint (A k) C (Z k)).Reg k) = portCost cost →
        OracleComp.IsCostBounded ((E k).count _)
          (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (T k) := by
      intro cost hle hc
      have h1 := h k cost 1 (fun q _ => hle q)
      rw [Nat.mul_one] at h1
      rw [hc]
      exact h1
    refine key (fun q => match q with | .inr (_, .eval) => 1 | _ => 0) ?_ ?_
    · intro q; split <;> simp
    · funext q
      rcases q with n|op|⟨i|⟨c,_|ws⟩,e⟩ <;> rfl
  · have h1 := h k (fun _ => 1) 1 (fun _ _ => le_rfl)
    rw [Nat.mul_one] at h1
    exact h1

open Filter in
/-- Analytic assembly with the dependent control interface and the weaker test predicate. -/
theorem close_of_tests
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise)
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork) (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (z : ℕ → List Bool) (q : ℕ → ℕ) (hq : PolynomiallyBounded q)
    (hb : ∀ k, OracleComp.IsCostBounded ((E k).count _)
      (Global.AuthenticatedAbsorb.joint (A k) C (Z k) k (z k)) (q k))
    (ht : ∀ i : Fin 3, Reduces (fun k =>
      wordTest k (slotTest (tests E sid port external party A C Z z) i k)
        (context k (slotTest (tests E sid port external party A C Z z) i k)))) :
    Negligible (fun k => Game.advantage
      (Computational.Global.run (setup E sid port) (real E sid port (LA := LA) external party) A C Z k (z k))
      (Computational.Global.run (setup E sid port) (ideal E sid port (LA := LA) external party)
        (simulator E sid port external party A) C Z k (z k))) := by
  let L := tests E sid port external party A C Z z
  have hlen : ∀ k, (L k).length ≤ 3 := by
    intro k
    change (keyTests k (E k) sid _ _ C).length ≤ 3
    unfold keyTests
    split
    · simp
    · split
      · exact (senderTests_length _ _ _ _ _).le
      · simp
  have hslot (i : Fin 3) : Small (fun k => charge k (slotTest L i k)) :=
    charge_negligible' hard (slotTest L i) (ht i)
  have three : ∀ k, ((L k).map (charge k)).sum ≤
      (charge k (slotTest L 0 k) + charge k (slotTest L 1 k)) + charge k (slotTest L 2 k) := by
    intro k
    have h0 : 0 ≤ charge k (fun _ => PMF.pure false) := by unfold charge; positivity
    have hl := hlen k
    unfold slotTest
    match hL : L k with
    | [] => simp; linarith
    | [x] => simp; linarith
    | [x,y] => simp; linarith
    | [x,y,w] => simp [add_assoc]
    | _ :: _ :: _ :: _ :: _ => rw [hL] at hl; simp at hl; omega
  have hsum : Small (fun k => ((L k).map (charge k)).sum) :=
    ((Small.add (hslot 0) (hslot 1)).add (hslot 2)).mono three
  have h := hsum.add (residual_small (fun _ => C) hq)
  refine negligible_of_eventually_le h ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hr := run_bound E sid port external party A C Z z k hk (q k) (hb k)
  rw [← NNReal.coe_le_coe, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  exact hr.trans (Real.le_coe_toNNReal _) |>.trans (le_of_eq rfl)

open DepWordInterface Computational.Global in
/-- Conditional assembly: everything except the honest certificate, the controller
certificate, the port obligations and the test implementations is discharged here. -/
theorem emulates_of_tests
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise)
    (normP : party.words.UniformNormalization) (normG : port.words.UniformNormalization)
    (cardP : HasLendCard 2 party.words party.card) (cardG : HasLendCard 2 port.words port.card)
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (fits : ∀ k q r, ((exports (deployment E sid port)
      (boundary (LA := LA) external party)).reply k q r).length ≤ cap k)
    (fitsI : ∀ k q r, ((imports (source E sid port (LA := LA) external party raw rwords)).reply k q r).length ≤ cap k)
    (s : DepQPTCertificate (fun k C => (Quantum.GlobalPort.routeAccess
        ((E k).controller sid (enc k) (key k))) k C)
      ((idealRouted (LA := LA) external party iraw iwords).words.sum port.words)
      (realRouted (LA := LA) external party raw rwords).words
      (lendSum (idealRouted (LA := LA) external party iraw iwords).lend port.lend)
      (realRouted (LA := LA) external party raw rwords).lend)
    (cardCost : ComputableInPolyTime
      (fun x : PPTParam 2 × (port.words.Channel × List Bool) =>
        port.card x.1.secParam (port.words.decodeQuery x.1.secParam x.2.1 x.2.2))
      (encProd (encPPTParam 2) (encProd (encFinite port.words.Channel) encBits)) encUnary)
    (capP : Polynomial ℕ)
    (fitsP : ∀ k q r, (((realRouted (LA := LA) external party raw rwords).words.sum port.words).reply k q r).length ≤ capP.eval k)
    (size : PPTParam 2 → ℕ)
    (hsize : PolyBounded (fun p => (encPPTParam 2 p).length) size)
    (bounded : ∀ (p : PPTParam 2) (st : ((Quantum.GlobalPort.routeAccess
        ((E p.secParam).controller sid (enc p.secParam) (key p.secParam))) p.secParam p.corrupted).State),
      ((s.codec p.secParam p.corrupted).enc st).length ≤ size p)
    (testsOK : ∀ A, (source E sid port (LA := LA) external party raw rwords).Eligible A →
      ∀ (C : Finset (Fin 2))
        (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C),
        (source E sid port (LA := LA) external party raw rwords).Tests A C Z →
      ∀ z : ℕ → List Bool, PolynomiallyBounded (fun k => (z k).length) →
      ∀ i : Fin 3, Reduces (fun k =>
        wordTest k (slotTest (tests E sid port external party A C Z z) i k)
          (context k (slotTest (tests E sid port external party A C Z z) i k)))) :
    Computational.Global.EmulatesOn (setup E sid port)
      (source E sid port (LA := LA) external party raw rwords)
      (target E sid port (LA := LA) external party iraw iwords)
      (real E sid port (LA := LA) external party) (ideal E sid port (LA := LA) external party) := by
  intro A hA
  refine ⟨simulator E sid port external party A,
    simulator_eligible E sid port external party raw iraw rwords iwords A hA s normG cardCost capP fitsP
      size hsize bounded,
    carry E sid port external party raw iraw rwords iwords A, ?_⟩
  intro C Z hZ z hz
  obtain ⟨a,ha,T,hT,hb⟩ := caller_budget E sid port external party raw rwords normP normG cardP cardG
    hcap fits fitsI A hA C Z hZ z hz
  exact close_of_tests E sid port external party hard A C Z z T hT (fun k => (hb k).1)
    (testsOK A hA C Z hZ z hz)

/-! ## Leaf interfaces for the test implementations (statements only) -/

/-- T0: the dummy slot. -/
theorem reduces_const (c : ∀ k, Context k) :
    Reduces (fun k => wordTest k (fun _ => PMF.pure false) (c k)) := sorry

/-- T-S: one corrupt-sender column, for arbitrary branch, hybrid set and row context. -/
theorem sender_slot_reduces
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork)
    (hA : (source E sid port (LA := LA) external party raw rwords).Eligible A)
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) {0})
    (hZ : (source E sid port (LA := LA) external party raw rwords).Tests A {0} Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (a : ∀ k, (shape k).A) (B : ∀ k, Finset (shape k).A) (c : ∀ k, Context k) :
    Reduces (fun k =>
      let ctx := Global.AuthenticatedAbsorb.joint (A k) {0} (Z k)
      wordTest k (Switch.test (key k)
        ((E k).senderView sid (enc k) (key k) (ctx k (z k)) (ctx.init k (z k)) ((shape k).bits.symm 0))
        (B k) (a k)) (c k)) := sorry

/-- T-H: one honest-honest column. -/
theorem honest_slot_reduces
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork)
    (hA : (source E sid port (LA := LA) external party raw rwords).Eligible A)
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) ∅)
    (hZ : (source E sid port (LA := LA) external party raw rwords).Tests A ∅ Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (fake : Bool) (c : ∀ k, Context k) :
    Reduces (fun k =>
      let ctx := Global.AuthenticatedAbsorb.joint (A k) ∅ (Z k)
      wordTest k (honestTest k (E k) sid (ctx k (z k)) (ctx.init k (z k)) fake) (c k)) := sorry

/-- T-A: slot bookkeeping. -/
theorem slots_reduce
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork)
    (hA : (source E sid port (LA := LA) external party raw rwords).Eligible A)
    (C : Finset (Fin 2))
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (hZ : (source E sid port (LA := LA) external party raw rwords).Tests A C Z)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length) (i : Fin 3) :
    Reduces (fun k =>
      wordTest k (slotTest (tests E sid port external party A C Z z) i k)
        (context k (slotTest (tests E sid port external party A C Z z) i k))) := sorry

/-- Tape mixtures: binary-style derandomization. -/
theorem Reduces.of_mixture {g : ℕ → List Bool → Game}
    {R : ℕ → Type} [∀ k, Finite (R k)] (tape : ∀ k, PMF (R k))
    (word : ∀ k, R k → List Bool) {size : ℕ → ℕ} (hsize : PolynomiallyBounded size)
    (hword : ∀ k r, (word k r).length ≤ size k)
    (a : QuantumAdvice) (T : ℕ → List Bool → Game) (hT : IsQPTWithAdvice a encBool T)
    (z : ℕ → List Bool) (hz : PolynomiallyBounded fun k => (z k).length)
    (ε : ℕ → NNReal) (hε : Negligible ε)
    (approx : ∀ k x, Game.advantage (g k x) ((tape k).bind fun r =>
      T k (encProd encBits encBits (encProd encBits encBits (word k r, z k), x))) ≤ ε k) :
    Reduces g := by
  choose r hr using fun k => QromOT.BatchOT.Global.CertifiedSender.fix_tape
    (LWE.realEnsemble n samples width gaussianNoise k) (LWE.uniformEnsemble n samples width k)
    (tape k) (g k)
    (fun r x => T k (encProd encBits encBits (encProd encBits encBits (word k r, z k), x)))
    (ε k) (approx k)
  refine ⟨a, T, fun k => encProd encBits encBits (word k (r k), z k), fun k => ε k + ε k, hT, ?_,
    hε.add hε, fun k => ?_⟩
  · simp only [length_encProd, encBits_apply]
    have hw : PolynomiallyBounded (fun k => (word k (r k)).length) :=
      hsize.mono (Filter.Eventually.of_forall (fun k => hword k (r k)))
    exact (((PolynomiallyBounded.const 2).mul hw).add (PolynomiallyBounded.const 1)).add hz
  · have h := hr k
    unfold gaussianAdv
    rw [add_assoc] at h
    exact h
end QromOT.BatchOT.Grouped.Lattice.Certified

namespace QromOT.BatchOT.Grouped.Lattice.Certified
#print axioms simulator_eligible
#print axioms carry
#print axioms caller_budget
#print axioms close_of_tests
#print axioms emulates_of_tests
#print axioms Reduces.of_mixture
end QromOT.BatchOT.Grouped.Lattice.Certified

/-! ## Concrete instance and public statements (stubs) -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open scoped Classical

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)

def encoding (k : ℕ) : (shape k).Encoding Sid := sorry
def setupPort : SetupPort (encoding (Sid := Sid)) := sorry
def partyPort : PartyPort := sorry
def rawReal : RawPort realNetwork := sorry
def rawIdeal : RawPort idealNetwork := sorry
def routedReal : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (shape k).Schedule)
    (RoutedNetR (OTOutput (batch k).Output) (Option (shape k).Message))) := sorry
def routedIdeal : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (Sim.Back (shape k)))
    (RoutedNetR (OTOutput (batch k).Output) Sim.Reply)) := sorry

variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- General control interface with polynomial reply bound. -/
theorem gaussian_global_four_way_ot
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise) :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
        ((real encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
      (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
      (DepWordInterface.lendSum partyPort.lend rawReal.lend)) ∧
    Computational.Global.EmulatesOn (setup encoding sid setupPort)
      (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal)
      (target encoding sid setupPort (LA := LA) external partyPort rawIdeal routedIdeal)
      (real encoding sid setupPort (LA := LA) external partyPort)
      (ideal encoding sid setupPort (LA := LA) external partyPort) := sorry

open Global.RegevInstance (ControlLend control) in
/-- Public theorem on the same concrete control interface as the binary theorem. -/
theorem _root_.QromOT.regev_realizes_four_way_ot
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise) :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
        ((real encoding sid setupPort (LA := ControlLend) control partyPort).protocol k) k C)
      (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
      (DepWordInterface.lendSum partyPort.lend rawReal.lend)) ∧
    Computational.Global.EmulatesOn (setup encoding sid setupPort)
      (source encoding sid setupPort (LA := ControlLend) control partyPort rawReal routedReal)
      (target encoding sid setupPort (LA := ControlLend) control partyPort rawIdeal routedIdeal)
      (real encoding sid setupPort (LA := ControlLend) control partyPort)
      (ideal encoding sid setupPort (LA := ControlLend) control partyPort) :=
  gaussian_global_four_way_ot sid (LA := ControlLend) control n_ppt.polynomiallyBounded
    (fun _ _ _ => le_of_eq List.length_ofFn) hard

end QromOT.BatchOT.Grouped.Lattice.FourWay
#check @QromOT.regev_realizes_four_way_ot

```
