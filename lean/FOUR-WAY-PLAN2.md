# Four-way QPT certificate: second audit and plan for the remaining leaves

Audited at `74cdb43` (branch `claude/lean-proofs-qpt-handoff-374b02`). Companion to
`FOUR-WAY-AUDIT.md`. Nothing in the repository was changed other than this file. Every Lean
block marked **elaborated** was checked with `lake env lean` from `lean/` against `74cdb43`
(stubs end in `sorry`); the checked sources are reproduced in Appendices A to C. Blocks marked
**shape** were not elaborated.

## 0. Summary

Two of the five leaf statements cannot be proved as stated, and both problems come from my first
audit (Appendix A of `FOUR-WAY-AUDIT.md`), not from the workers.

1. **`honest_certificate` is false (machine-checked).** `E.read` and `E.publicRead` apply the
   constant-XOR unitary `OracleLayout.xorConstGate` on `address.width + width > 3` wires.
   `DepQPTCertificate.elementary` requires every unitary of every activation to be elementary
   (arity at most 3). Appendix A proves `honest_certificate_false : Nonempty (DepQPTCertificate …) → False`
   with axioms `propext, Classical.choice, Quot.sound`. The same argument makes
   `controller_certificate` uninhabited (for `C ≠ univ`) and makes the target `Eligible` unreachable.
   The binary theorem avoids this by certifying `lowerProtocol`/`lowerScoped` variants
   (`CertifiedRealExec`, `CertifiedSimLowerExec`). Both are fully generic. Fix: package **R1**
   (Appendix B, elaborated, including the two exec equalities and the lowered `simulator_eligible`).
   The public statement changes from `real` to `realL`.
2. **`Function.invFun (E.answer x)` makes the `handle` field unprovable.** `IsOraclePPTOn` of
   `qWordHandleDep` quantifies over every oracle behaviour, so the measured word `y` is arbitrary.
   Off the range of `E.answer x` (padded codes are not surjective) `invFun` returns
   `Classical.arbitrary`, which no uniform word program can be proved to output. My first audit
   called this harmless; that was wrong. The binary proof has the same issue and solves it with an
   explicit default (`Fallback*`, about 1.5k lines of live-execution bridging). Fix: package
   **D0b**, a small edit that gives `Encoding` an explicit decoder (six `invFun` sites in
   `Native`, `Action`, `Mount`, `Resolve`). Needs the same approval as Q2.
3. Everything else merged since the first audit is sound as far as I checked: no forbidden
   constructs, stub statements unchanged, ports and codes are forced faithful by their types.
4. One coverage gap: W8 seeds only the local table of the honest test. `honestView` also draws a
   uniform foreign table `Base S Sid`. Package **W8b** (analogue of W7b) is required before X5.
5. The remaining work is decomposed into 51 packages (section 3). Ten can start now (waves 0 and 1) and
   do not depend on D0/D0b.

## 1. Audit findings

### 1.1 Checks run

| Check | Result |
|---|---|
| `grep` for `sorry`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque`, `admit` under `Certified/` | Only the five declared stubs (`Honest/Main.lean:32`, `Controller/Main.lean:36,45`, `Sender/Main.lean:49`, `HonestSlot/Main.lean:47`) |
| `git diff --stat 810f975..74cdb43` outside `Certified/` | Only `FOUR-WAY-AUDIT.md` and `QromOT/Grouped/Certified.lean` |
| Stub statements versus Appendix A of the first audit | Unchanged (read side by side) |
| `#print axioms` on `setup_norm`, `setup_card`, `Wire.party_norm`, `routed_fit`, `reduces_const`, `Seeded.sender_poly_shape`, `Seeded.honestTest_poly` | `[propext, Classical.choice, Quot.sound]` |
| `#print axioms` on `slots_reduce`, `QromOT.regev_realizes_four_way_ot` | adds `sorryAx` (through the stubs only) |
| `set_option` usage | heartbeats, `respectTransparency false`, `synthInstance.maxSize`, linter options only |

### 1.2 Fidelity of merged definitions

- **Presentations and codes.** `setupPort`, `Wire.party`, `Wire.rawReal`, `Wire.rawIdeal`,
  `Wire.routedReal/Ideal` are `Presentation`/`DepWordInterface` values over the real typed ports,
  so `decodeQuery_request`, `decodeReply_reply` and the lend equivalences are proof obligations of
  the structure and cannot be vacuous. Normalization and lend-card facts are proved, not assumed.
- **`encoding`.** `address := addressCode Sid k` is a `BitCode` (injective with decoder,
  `encoding_address_dec`), `answer := answerEmb k` is an embedding. Not surjective, see 1.4.
- **`setupEntry` (sessionless entries).** Correct. `Writes (shape k).Value` is a list of
  `Σ x, Value x` with no session; `ProgrammableRO.program` writes at the session of the
  authenticated origin, which the request word carries (`delimit (originEnc Sid c)`). The entry
  word uses the zero-width format session. The lend of an evaluation is `address.width + width`
  at the real `Sid` (`setupPort_card_eval`), independent of the entry format.
- **Caps.** `exports_fit`, `imports_fit`, `routed_fit` are proved by cases on the channel; the
  common cap `Wire.replyCap k + cap k` is polynomial. Fine.
- **W0, W6.** `slots_reduce` is proved for arbitrary `(a, B)` by membership, as required.
- **W5.** `assemble_ppt` matches the shape requested and agrees with `unpack` on all words.
- **W7, W7b, W8.** Exact equalities for every challenge. Degree `2Q + 220k + 388` local, `2Q`
  foreign. `sender_poly_shape` needs `ok : E.allowed sid {0} Y`; `joint_allowed`
  (`Grouped/Authority.lean`) supplies it.

### 1.3 Finding F1 (critical): the certified machines are not elementary

```
Native.lean:53   .inl ⟨w, Function.Embedding.inl, .unitary (OracleLayout.xorConstGate a)⟩
Action.lean:93   same, in E.publicRead
Certificate.lean (CSLib)   elementary : ∀ κ C q s, QueriesSatisfy IsElementaryReq (((M κ C).handle q).run s)
```

Appendix A (elaborated, no `sorry`): from any certificate for the stated honest machine, the
activation `.inr (.deliver 1)` at `k = 0`, `C = ∅`, phase `start` yields
`Elementary (xorConstGate _)` on at least four wires, contradicting
`CertifiedSimElementary.elementary_arity`. So the first conjunct of
`gaussian_global_four_way_ot` is false and the public theorem cannot be proved as stated.

Repair (package R1, Appendix B, elaborated):

```lean
def realL : Family (deployment E sid port) (boundary external party) realNetwork where
  reg k _ := (E k).Scratch
  protocol k := CertifiedRealExec.lowerProtocol ((E k).real sid (enc k) (key k))
def controllerL (k : ℕ) : (E k).Controller sid :=
  CertifiedSimLowerExec.lowerScoped ((E k).controller sid (enc k) (key k))
def simulatorL A := fun k => compSim (A k) (controllerL E sid k)
theorem run_realL … : run (setup …) (realL …) A C Z k z = run (setup …) (real …) A C Z k z
theorem run_simulatorL … : run (setup …) (ideal …) (simulatorL … A) C Z k z = run (setup …) (ideal …) (simulator … A) C Z k z
theorem simulatorL_eligible …   -- as simulator_eligible, for controllerL
```

`run_bound`, `close_of_tests`, `emulates_of_tests` are then restated for `realL`/`simulatorL` by
rewriting with the two equalities. The slot leaves and all of W0 to W8 are unaffected (they are
about the abstract games). Activations of `realL` unfold by `rfl` to
`simulate component (simulate (replace BasisGates.load) (simulate (E.read sid (active q)) (network C q st)))`
(`realL_net`, Appendix C), which is the form the binary lemmas `lower_read`,
`lowered_stamped_read`, `satisfies_simulate`, `machine_elementary` consume.

### 1.4 Finding F2 (critical): `Function.invFun (E.answer x)` on arbitrary replies

`E.read`, `E.publicRead`, `Mount.load`, `Resolve.resolve_read` return
`Function.invFun (E.answer x) (fun j => y (Fin.natAdd _ j))`. On the live path `y` is in the
range and `encoding_invFun_answer` applies. The certificate's `handle` field is an equality of
oracle programs for every oracle, so the word program must also match on off-range `y`, where the
value is `Classical.arbitrary ((shape k).Value x)`. It depends only on `(k, purpose)` but is
opaque, so `ComputableInPolyTime (fun k => word (answerCode k d) (Classical.arbitrary _))` cannot
be proved. `answerEmb` cannot be made surjective (one width for twelve purposes).

Repair options:

- **D0b (recommended).** Add to `Shape.Encoding`
  `decode : (x : S.Address) → (Fin width → Bool) → S.Value x` and
  `decode_answer : ∀ x v, decode x (answer x v) = v`, and replace the six `invFun` uses
  (`Native.lean:61`, `Action.lean:101`, `Mount.lean:25,46`, `Resolve.lean:47,60`) and the two
  constructors (`Resolve.finite`, `Certified/Codes/Encoding.lean`; the latter with
  `decode x y := (readAnswer k x y).getD (zero of the answer code)`, a concrete default). The two
  proofs that use `Function.leftInverse_invFun` switch to `decode_answer`. Estimated diff under
  150 lines plus a full rebuild of `QromOT.Grouped`. Same class of change as D0; do both in one
  package.
- **Alternative without touching audited files.** Keep `E.real`, define an explicit-default
  machine in `Certified/`, and prove execution equality on live runs, as binary does
  (`Honest/Fallback*`, `Simulator/Explicit/*Live*`, `*Stock*`, about 1.5k to 2.5k lines). Not
  recommended.

### 1.5 Finding F3: the honest test's foreign table is not seeded

`honestView` is `Switch.mix (𝒰 (Base S Sid)) …`. `honest_seeded`/`honestTest_poly` replace only
the local table. A word test cannot hold a uniform `Base S Sid`. Package W8b (statement
elaborated, Appendix C) mirrors `sender_seeded_all`.

### 1.6 Minor notes

- `Wire.rawIdeal` has reply caps and `HasLendCard` but no `UniformNormalization` lemma. Not
  needed by `emulates_of_tests`. X3 will show whether it is needed.
- `Certified/Sample/` (X2a) is not merged; not audited.
- The seeded results are stated for a caller program `Y : E.CallerProgram W Bool`. X4/X5 use
  them at `Y := joint (A k) C (Z k) k (z k)`, the same term `caller_budget` bounds.

## 2. Remaining leaves: overview

### 2.1 What the binary proof teaches (read from source)

| Binary piece | Role | Reuse for four-way |
|---|---|---|
| CSLib `IsOraclePPTOn.{bind_with, map_with, ite, finite_cases, seq, of_eq, preprocess, query_take, iterateWith_of_bounded_growth, foldlM_of_bounded_growth, mapM_with_of_bounded_output}` | all program composition | direct |
| `Simulator/WordStage.lean` (`WordStage` with `run`, `ppt`, `exact`; `bind`, `map`, `pureWord`, `ofEq`) | typed-to-word stages; exactness only on canonical words | direct; it is the core of X1 |
| `Execution/ReadWord.lean` (`readAt`, `readPort`, `readPort_ppt`, `lower_read`), `Honest/Read.lean` (`lowered_stamped_read`), `Simulator/Read.lean` (`simulator_read_ppt`, `answerPrefix`), `Execution/XorWord.lean` | one coherent basis read as a word program and its lowering | direct (generic in `WordInterface`, lend, `WirePos`) |
| `Simulator/Link/{Lower,LowerController,LowerExec,LowerEq,LowerRun}`, `Execution/RealExec.lean` | lowering to elementary gates, exec equalities, `machine_elementary`, `satisfies_simulate` | direct |
| `Honest/State.lean` (`wordCodec`, `readWord`), `PartyUniform*` (`HasWidth`, `HasValidation`, `normalize_ppt`, `valid_prod`, `valid_tagged`, `valid_pi`), `Honest/Size.lean` (`preserve_fixed`), `Honest/Init.lean` (`packed_ppt`), `Simulator/Explicit/Transport.lean` | fixed-width state codecs, `normalize`, `preserve` with growth 0 | direct |
| `Execution/GlobalComp*.lean` (`CertifiedGlobalComp.certificate`) | attaches the controller certificate | direct (already in the spine) |
| `Execution/AuxLink.lean` (`linkInput`, `IsQPTWithAdvice.linkInput`), `FixTape.lean` | host a certified closed machine under the QPT caller; fix a tape | direct |
| `Oracle/Gate/{Basic,Run,Clean,Dispatch,Adaptive,Guard,Time,Uniform,Words}`, `Oracle/Hash/{Horner,Coherent,Binary,Banks,Dispatch,Overlay,ReplayFrame,QueryAddress}` | coherent evaluation of a seeded table as a clean compiled circuit on lent wires | direct in structure; W7b already instantiated the hash side (`exists_cleanQuery`, `polyTime_queryEval`) |
| `Regev/Encoding/Kernel.lean` (`emit`, `Regev.pub_ppt`, `Regev.head`, `Regev.body`, decryption kernel) | lattice arithmetic word kernels | reusable at the kernel level: `batch k` uses the same `scheme.pub/head/body/dec` |
| `Honest/*` stage files, `Simulator/Explicit/*`, `Reduction/*`, `Sampling/*`, `Reduction/Codec/*`, `Execution/OneRead*`, `TapeReader`, `MatrixLedger` | binary party steps, binary state layouts, `KeyReplyPort` readers | templates only |

Structural facts that shape the plan:

- The binary honest certificate never samples in an activation; all randomness is drawn at
  `init`. The same holds for `E.real` (`network` is deterministic given the table).
- The binary reduction machines run the honest parties **classically** on a table view. The
  four-way games do the same: `plainReal` uses `networkAt (localTable sid g) C q st`. So X4/X5
  need the party steps as word programs over a *classical* table reader, while X2/X3 need the
  same steps over the *coherent* read. One compiled program over an abstract fetcher serves all
  four. This is the X1 design below.
- `Reduces.of_mixture` accepts any finite tape law. Putting **every** classical draw of the test
  (both seeds, hybrid columns, key coins, both parties' coins, first packet, masks) on the tape
  makes the reduction machine's `init` deterministic and the approximation error zero. X4 and X5
  therefore need no samplers and no closeness argument.
- `PublicRun.from_classical` (`Grouped/PublicRun.lean`) already converts `E.play F μ Y ρ` into a
  machine run `B.run Y ρ` for an endpoint with a classical model. X4 uses it to get from the
  seeded test to a machine run.

### 2.2 X1: one compiler, three fetchers (elaborated, Appendix C)

```lean
def fetchWord (k) (x : (shape k).Address) : List Bool        -- tag ++ input code ++ zeros (no session)
def valueWord (k) (x) (v : (shape k).Value x) : List Bool     -- word (answerCode k x.1) v
structure Fetcher (Op) [DecidableEq Op] {α} (i : α ↪ List Bool) (κ : α → ℕ) where
  typed : ∀ a (x : (shape (κ a)).Address), FunctionOracleComp Op ((shape (κ a)).Value x)
  run   : α × List Bool → FunctionOracleComp Op (List Bool)
  ppt   : IsOraclePPTOn (encProd i encBits) encBits run
  exact : ∀ a x, run (a, fetchWord (κ a) x) = valueWord (κ a) x <$> typed a x
def Fetcher.interp (F) (a) (p : (shape (κ a)).Code β) : FunctionOracleComp Op β := simulate (F.typed a) p
abbrev Compiled (F) (code : ∀ a, BitCode (Y a)) (p : ∀ a, (shape (κ a)).Code (Y a)) :=
  WordStage i code (fun a => F.interp a (p a))
def Compiled.fetch …   def Compiled.bind …   def Compiled.vector …   def Fetcher.comap …
```

The index `α` carries the parameter and whatever state the fetcher needs. Instances:

| Fetcher | `Op` | `typed a x` | Used by |
|---|---|---|---|
| `honestFetch sid i` | `DeviceOperation ⊕ Bool` (setup channels) | lowering of `replace load` of `component` of `E.read sid i x` | X2 |
| `simFetch sid C` | `DeviceOperation ⊕ (ideal ⊕ setup channels)` | lowering of `stamp` of `replace load` of `E.publicRead sid C x` | X3 |
| `tableFetch` | any (pure) | `pure (T x)` for the table `T` encoded in the index (seed, overlay, patch) | X4, X5 |

For the pure fetcher, `F.interp a p = pure v` follows from the existing `Reads.Returns` lemmas
(`start_returns`, `reply_returns`, `check_returns`, …), which is how the compiled party step is
connected to `networkAt`.

### 2.3 Leaves

| Leaf | Corrected statement | Structure |
|---|---|---|
| X2 `honest_certificateL` | Appendix C | codec `wordCodec (MemoryCode)`; `init` from X2a samplers; `handle` = `finite_cases` on channel: party (pure) or schedule (compiled `network` over `honestFetch`); `normalize` from `normalize_ppt`; `lendCard` const 0; `growth` 0, `preserve` from fixed width; `elementary` from `machine_elementary` |
| X3 `controller_certificateL`, `controller_boundedL` | Appendix C | `finite_cases` on `C ∈ {∅,{0},{1},univ}`; state code is a `dite` on `C`; mailbox for `univ`; `Sim.honest` for `∅`; `Sim.single` for the rest; ideal-network calls (`status`, `signal`, `submit`, `selected`, `send`) are word queries on the routed ideal channel with no lent wires; bound from fixed width |
| X4 `sender_slot_reduces` | unchanged | tape (all draws) → fixed-tape test = `play` (W7b) → machine run (`from_classical`) → clean-gate machine → certificate → `linkInput` → `closed_test` → `Reduces.of_mixture` with `ε = 0` |
| X5 `honest_slot_reduces` | unchanged | same pipeline with W8b and the book normal form (`observeBook`, `showBook`, `story`, `mode fake`) |

## 3. Package list

Conventions: all new files under `lean/QromOT/Grouped/Certified/`. Namespace
`QromOT.BatchOT.Grouped.Lattice.Certified` unless the file is instance-specific (`…FourWay`).
Each package: at most about 800 lines, builds alone with `lake build <module>`, no `sorry` in
owned files, `#print axioms` of its interface gives `propext, Classical.choice, Quot.sound` plus
`sorryAx` only through declared upstream stubs. Never `lake update`/`clean`/`cache`. Start every
file from the options block of `Family.lean`. "D0" in the dependency column means D0 and/or D0b.

### 3.0 Statement repairs and source edits

| Id | Goal | Owned paths | Depends | Interface | Acceptance | Size | Pitfalls |
|---|---|---|---|---|---|---|---|
| **R1** | Lowered spine | new `Lowered.lean`; edits `Budget.lean`, `Close.lean`, `Theorem.lean`, `Honest/Main.lean`, `Controller/Main.lean`, `Assembly/Caps.lean` (integrator only) | none | Appendix B: `realL`, `controllerL`, `simulatorL`, `run_realL`, `run_simulatorL`, `simulatorL_eligible`; restated `close_of_tests`, `emulates_of_tests`; stubs `honest_certificateL`, `controller_certificateL`, `controller_boundedL`; public theorems about `realL` (Appendix C) | `lake build QromOT.Grouped.Certified`; axioms of the public theorem unchanged except the renamed stubs | 250 | Statement change of the public theorem: needs the author's approval (new Q7). Keep `real`/`simulator` and the `rfl` examples; they are still used by `run_bound`. |
| **D0** | Canonical enumerations in `gather`, `writes`, `extract` | edits `Grouped/Reads.lean`, `BankWrite.lean`, `Extract.lean` and dependents | Q2 | Recommended form (shape): `gather (e : ι ≃ Fin m) f`, with the enumerations of `S.G`, `S.A`, `P.Row`, `P.Check`, … supplied as data fields of `Shape` (no new instance arguments on theorems); `writes`, `extract` over `List.ofFn`. Deliver lemma `gather_eq_vector : gather e f = (· ∘ e) <$> vector m (f ∘ e.symm)` | full baseline: `lake build Checks QromOT.Grouped QromOT.Theorem`, `Verify.lean` | 300 to 600 diff | Decide the interface on day one and publish it; X1d packages code against `gather_eq_vector`. |
| **D0b** | Explicit answer decoder | edits `Grouped/Native.lean`, `Action.lean`, `Mount.lean`, `Resolve.lean`, `Certified/Codes/Encoding.lean` | Q2-like approval | `Encoding.decode`, `Encoding.decode_answer`; `encoding_decode : (encoding k).decode x y = (readAnswer k x y).getD _`; `encoding_decode_ppt` (prefix read then validate, by purpose) | as D0 | 150 diff + 150 new | Same worker and same rebuild as D0. `readAnswer` must be total and polynomial time on arbitrary words. |

### 3.1 X1: compiler (`Compile/`)

| Id | Goal | Owned paths | Depends | Interface | Acceptance | Size | Pitfalls |
|---|---|---|---|---|---|---|---|
| **X1a** | Fetcher and stage core | `Compile/Core.lean` | none | Appendix C: `fetchWord`, `valueWord`, `Fetcher`, `Fetcher.comap`, `Fetcher.interp`, `Compiled`, `Compiled.fetch`, `Compiled.bind`; plus `Compiled.map`, `Compiled.pure`, `Compiled.ite`, `Compiled.ofEq`, `interp_bind`, `interp_pure`, `interp_get` | elaborated statements unchanged | 350 | `fetchWord` must agree with the address part of `setupEntry` (`encoding_address_word` at the format session). `Fetcher.run` is fed arbitrary words; exactness is only on canonical ones (as `WordStage.bind`). |
| **X1b** | Vector combinator | `Compile/Vector.lean` | X1a | Appendix C: `Compiled.vector` for `Reads.vector (m a) (fun j => p a j)` with output code `(code a).pi (m a)`; nested form for `vector` of `vector` | as stated | 600 | Hardest generic piece. Use `IsOraclePPTOn.iterateWith_of_bounded_growth` with state (position, accumulated word); growth is the fixed element width. Model on `Honest/Sparse.lean` `wordLoop_ppt`/`wordLoop_eq`. `Fin.cons` order of `Reads.vector` is index order; the word of `BitCode.pi` must match it. |
| **X1g** | `gather` wrapper | `Compile/Gather.lean` | X1b, D0 | `Compiled.gather` from `gather_eq_vector` and a polynomial-time re-indexing of the word | | 150 | Tiny; exists so that X1d does not mention the enumeration. |
| **X1k1** | Lattice kernels | `Compile/Kernel/Regev.lean` | none | word programs with exactness for `(batch k).pubKey`, `.encrypt` (head and two bodies), `.dec`, `formatValid` on the codes of W2 (`Program` structures of `Honest/Primitives.lean` style) | each `*_ppt` and `*_exact` | 500 | Reuse `Regev.pub_ppt`, `Regev.head`, `Regev.body`, the decryption kernel from `Regev/Encoding/Kernel.lean` at the `emit` level; do not go through binary `mainWord`. |
| **X1k2** | Linear kernels | `Compile/Kernel/Linear.lean` | none | `mix (P.column A j) x`, `mix (P.outRow M j) x`, `lam P.π δ b v`, `P.π`, `P.tweak`, `correct r σ x`, vector XOR/add on label and pad codes | | 500 | `Check.ix`, `Matrix.family`, `split k` indexing; `rawRows = n k + n k`. |
| **X1k3** | Layout and codec kernels | `Compile/Kernel/Layout.lean` | none | `S.layout.view a`, `.symm`, `S.layout.inner`, `S.tail`, `S.coord`, `S.bits`, `S.codec.pack/unpack` (masked), `LocalCodec.input/output` for `shape k` | | 500 | Four branches `Fin 2 → ZMod 2`; `branches` code of W2b. |
| **X1p1** | Receiver start programs | `Compile/Programs/Start.lean` | X1a, X1b, X1k1, X1k3, X1g | `Compiled` for `Reads.readPad`, `firstGroup`, `start`, `key`, `prepare` (for every fetcher) | | 600 | State all programs for an arbitrary `F : Fetcher Op i κ` with index `α` giving access to the argument words by polynomial-time projections. |
| **X1p2** | Sender reply | `Compile/Programs/Reply.lean` | X1p1, X1k1, X1k2 | `Compiled` for `makeBody`, `reply` | | 700 | Nested `gather` over `G × A`, `G × H × b`, checks × bits. |
| **X1p3** | Receiver check | `Compile/Programs/Check.lean` | X1p1, X1k1, X1k2 | `Compiled` for `decrypt`, `check` (output `Option (Row → L)`) | | 600 | The final `if (∀ i a, formatValid …) ∧ (∀ j, …)` is a classical decision; compile it as an explicit loop. |
| **X1p4** | Payload and finish | `Compile/Programs/Payload.lean` | X1p1, X1k2 | `Compiled` for `payload`, `finish` | | 400 | |
| **X1n** | Network step | `Compile/Programs/Network.lean` | X1p1 to X1p4, X2s | `Compiled F memCode⊗replyCode (fun a => network (C a) (q a) (st a))` over index `(k, C, schedule word, memory word)`; corollary for `senderStep`, `receiverStep` | | 600 | Dispatch on phase tags and mailbox tags of the memory code; every non-matching case is `pure (none, st)`. |
| **X1s1** | Simulator reads | `Compile/Programs/SimReads.lean` | X1p1, X1k1, X1k2 | `Compiled` for `Reads.split`, `publicKeys`, `unmask`, `selectedPayload`, `fetch .first` | | 600 | Read `SimReads.lean`, `Inspect.lean` first. |
| **X1s2** | Extraction | `Compile/Programs/Inspect.lean` | X1s1, D0 | `Compiled` for `Reads.inspect` including `extract` (argmax over `candidates`) | | 700 | `|G|·|A|·|I|` candidates with product scores; tie-breaking is fixed by D0. Spike S5 first. |

### 3.2 X2: honest certificate (`Honest/`)

| Id | Goal | Owned paths | Depends | Interface | Acceptance | Size | Pitfalls |
|---|---|---|---|---|---|---|---|
| **X2a** | Exact samplers (running) | `Sample/*` | none | `IsPPTOn` word samplers for `receiverCoins`, `senderCoins`, `Sim.init` draws | | | |
| **X2s** | State code | `Honest/State.lean`, `Honest/StateAux/*` | none | Appendix C `MemoryCode` instance: `memoryCode : ∀ k, BitCode (shape k).Memory`, `HasWidth`, `HasValidation`, default word; codes for `Receiver`, `Sender`, `Phase`, `Option Message`; `partySlots`: polynomial-time field projections and updates (`slice`/`put`) | | 700 (split Receiver/Sender codes from Memory if needed) | Fixed width for every phase (pad the `Phase` payloads). Reuse `Wire.message`, `fields`, W2b codes. |
| **X2p** | Party activation | `Honest/Party.lean` | X2s | `ComputableInPolyTime` word step for `Shape.party C i x st` with exactness on canonical words | | 350 | `realL_party` (Appendix C) shows the typed side is `pure`. |
| **X2r** | Coherent fetcher | `Honest/Fetch.lean` | X1a, D0b | `honestFetch sid i : Fetcher (DeviceOperation ⊕ Bool) …` with `typed` the `qLowerWith` of `simulate component (simulate (replace load) (E.read sid i x))`; `ppt` from `readPort_ppt`/`simulator_read_ppt`; `exact` from `lowered_stamped_read` | | 450 | First show `E.read sid i x = decode <$> ReceiverBasisRead.readWord inl (address.enc (sid,x)) …` (shape of `Resolve.resolve_read`). Request word is `delimit (originEnc Sid (.component ⟨sid, some i⟩))` (`setupPort_request_eval`). The word program must normalize the answer prefix with the D0b decoder. |
| **X2l** | Lowering commutes with interpretation | `Honest/Lower.lean` | X2r | `qLowerWith … (simulate component (simulate (replace load) (simulate (E.read sid i) p))) = (honestFetch sid i).interp _ p` for every `p : S.Code α` | | 200 | Induction as in `Honest/LowerSource.lean` (`lower_source`). |
| **X2i** | Init | `Honest/Init.lean` | X2a, X2s | `IsPPTOn (encPPTParam 2) encBits (fun p => word (memoryCode p.secParam) <$> (… .init))` | | 300 | `init` is the same for every `C`. Use `HonestQPTInit.packed_ppt`. |
| **X2e** | Side fields | `Honest/Side.lean` | X2s | `normalize` (from `normalize_ppt`), `lendCard` (const 0), `preserve` with growth 0 (`preserve_fixed`), `elementary` (every activation is `machine_elementary` of a lowerable program: `satisfies_simulate` plus a four-query walk of `E.read`) | | 350 | `elementary` is independent of D0 and of the compiler. |
| **X2h** | Handle | `Honest/Handle.lean` | X1n, X2p, X2l | `IsOraclePPTOn (encHandlerCall …) (encProd encBits encBits) (fun x => qWordHandleDep M … own codec x.1 x.2.1 x.2.2)` | | 500 | Mirror `Honest/FinalStep.lean` (`wordStep_ppt`, `wordStep_exact`, glued by `of_eq`): normalize the state word, `finite_cases` on the export channel (party or schedule), then `ite` on corruption. `active q` selects the origin `i`. |
| **X2f** | Certificate | `Honest/Main.lean` | X2h, X2i, X2e, R1 | `honest_certificateL` | axioms clean | 150 | |

### 3.3 X3: controller certificate (`Controller/`)

| Id | Goal | Owned paths | Depends | Interface | Acceptance | Size | Pitfalls |
|---|---|---|---|---|---|---|---|
| **X3s1** | Simulator tape and memory codes | `Controller/State.lean` | X2s | codes with `HasWidth`/`HasValidation` for `Sim.Tape`, `Sim.Stage`, `Sim.Memory`, `Mail` | | 600 | `Tape.keys : G → A → KeyCoins`, `tags : Check → ZMod 2`. |
| **X3s2** | Per-corruption codec and bound | `Controller/Codec.lean` | X3s1 | `codeAt : ∀ k C, BitCode (routeAccess (controllerL …) k C).State` by cases on `C`; `stateWidth_poly`; transparent `codec := wordCodec …`; `codec_width` | | 400 | Keep the codec a transparent `def`: `controller_boundedL` unfolds it. State types differ by `C` (`Mail`, `S.Memory`, `Sim.Memory`); use `transfer (Equiv.cast …)` as `SimQPT.codeAt`. |
| **X3m** | Full-corruption mailbox | `Controller/Mail.lean` | X3s2 | branch certificate for `C = univ` (`route`), pure | | 300 | Independent of D0, X1. Good first package. |
| **X3r** | Simulator fetcher and ideal calls | `Controller/Fetch.lean`, `Controller/Ideal.lean` | X1a, D0b | `simFetch sid C` (origin `.adversary`, channel = setup eval inside the sum); word forms of `status`, `signal`, `submit`, `selected`, `send` on the routed ideal channel with exactness against the lowering of `E.physical` | | 700 (two files) | `routeAccess` wraps the handler in `stamp`; commute with `replace load` using `ReadOrder.stamp_replace`. `submit w` sends `encList (setupEntry k) w`: the order of `Encoding.writes` is fixed by D0. |
| **X3l** | Lowering for `Sim.Code` | `Controller/Lower.lean` | X3r | lowering of `simulate (E.physical sid C) p` distributes over `bind` for programs over `S.Value ⊕ₒ netSpec …` | | 250 | |
| **X3i** | Init | `Controller/Init.lean` | X2a, X3s2 | `init` field by `finite_cases` on `C` (`pure (none,none)`, honest coins, `Sim.init`) | | 350 | |
| **X3h0** | Honest-simulation branch | `Controller/Passive.lean` | X1n, X3l | branch PPT for `C = ∅` (`Sim.honest`: `status`, `network ∅ q fresh`, `signal`) | | 450 | |
| **X3h1** | Corrupt-receiver branch | `Controller/Receiver.lean` | X1s1, X3l | branch PPT for `C = {1}` (`Sim.receiver`, `receiverLast`) | | 550 | |
| **X3h2** | Corrupt-sender branch | `Controller/Sender.lean` | X1s1, X1s2, X3l | branch PPT for `C = {0}` (`Sim.sender`: `publicKeys`, `writes`, `inspect`, `unmask`, `send`) | | 700 | Longest branch; depends on extraction. |
| **X3e** | Side fields | `Controller/Side.lean` | X3s2 | `normalize`, `lendCard`, `preserve` (growth 0), `elementary` | | 350 | `elementary`: `publicRead` is lowerable, ideal calls are imports. |
| **X3f** | Certificate and bound | `Controller/Main.lean` | X3m, X3h0, X3h1, X3h2, X3i, X3e, R1 | `controller_certificateL` (a `def`), `controller_boundedL` | both together | 250 | `handle` by `finite_cases` on `x.1.corrupted` as `explicit_handle_from_cases`. |

### 3.4 X4: corrupt-sender reduction (`Sender/`) and shared reduction pieces (`Reduction/`)

| Id | Goal | Owned paths | Depends | Interface | Acceptance | Size | Pitfalls |
|---|---|---|---|---|---|---|---|
| **X4c** | Closed test | `Reduction/Closed.lean` | none | Appendix C `closed_test` | elaborated statement unchanged | 250 | Follow `HasPolyTimeView.exists_advised_closed_test` without the read: `Placed.exists_closed_run`, `exists_word_program`, `exists_advised_output`. |
| **X4t** | Sender tape | `Sender/Tape.lean` | none | `SenderTape k Q`, its law `tape`, word code `tapeWord` with polynomial length; `sender_tape : wordTest k (Switch.test …) (c k) x = (tape k).bind fun r => fixedTest k r (assembleWord …)` using `sender_poly_shape`, `test_mix`, `senderView_mix` | | 450 | Tape law is the product of the exact laws (no sampler needed). Seeds have degree `degree k (T k)` and `2 * T k` with `T` from `caller_budget`. |
| **X4o** | Classical table view | `Reduction/Table.lean` | X1a | `TableView`: index word = (local seed, foreign seed, patch cells, programmed cache); `tableFetch : Fetcher Op …` with `typed = pure (T x)`; `polyTime_queryEval` for the seeded part, first-match overlay for patch and cache | | 600 | The patch is `program k u (matrices.write (table c) C.1) (permute …)`: `n k` matrix cells plus the `FirstBank.put` cells; compute it once at boot. |
| **X4d** | Direct machine | `Sender/Direct.lean` | X4t | endpoint `direct k r ch` with state `Memory × cache`; `E.play (plainReal sid {0} S) (pure (m, fresh sid B T)) Y ρ = (direct …).run Y ρ` via `PublicRun.from_classical` | | 500 | Spell out the kernel cases of `World.kernel` (party, network, eval, program). |
| **X4g1** | Clean circuit family | `Reduction/Gate/Circuit.lean` | none | uniform `CleanXor.Family` computing the full answer function: address decode, session test, purpose dispatch, seeded polynomial (`exists_cleanQuery`), two overlay layers, `answerEmb` padding | | 800 | Riskiest package (spike S3). Template `Oracle/Gate/Overlay.lean` (`DoubleCircuit`, `exists_doubleQuery`). |
| **X4g2** | Clean machine equals direct machine | `Reduction/Gate/Run.lean` | X4g1, X4d | machine issuing compiled gate codes with private scratch has the same `run` as `direct` for callers within the write budget | | 600 | Template `Oracle/Gate/Sender.lean` `senderClean_run`; generic lemmas `run_lent`, `run_pad`, `Plan.run`. |
| **X4g3** | Gate budget and PPT | `Reduction/Gate/Budget.lean` | X4g1 | polynomial work/gate bounds; `guarded_ppt` instance | | 400 | |
| **X4m1** | Reduction machine codec and classical steps | `Sender/Machine.lean` | X1n, X2s, X4o | state code (memory word, cache list, tape words); word steps for party and network calls via `X1n` over `tableFetch`, connected to `networkAt` by `Returns` | | 600 | Growth is nonzero (cache); bound by request length. |
| **X4m2** | Reduction machine certificate | `Sender/Certificate.lean` | X4m1, X4g2, X4g3 | `DepQPTCertificate M closedWords (imports source) emptyLend (lendSum …)`; `IsDepReplyBounded`; boot `IsPPTOn` (deterministic parse of the input word) | | 700 | Machine implements `front ∘ setup` for the source imports (party ⊕ routed net ⊕ setup). `elementary`: only compiled elementary gates. |
| **X4f** | Assembly | `Sender/Main.lean` | X4c, X4t, X4d, X4g2, X4m2 | `sender_slot_reduces` | unchanged statement; axioms clean after upstream | 400 | Specialise to the concrete ports (the stub is stated for general `E`, `port`; either add the port hypotheses consumed by `caller_budget` or restate at `FourWay.encoding` and adjust `slots_reduce`). `caller_budget` supplies advice and budgets; `IsQPTWithAdvice.linkInput`; `closed_test`; `Reduces.of_mixture` with `ε = 0`. |

### 3.5 X5: both-honest reduction (`HonestSlot/`)

| Id | Goal | Owned paths | Depends | Interface | Acceptance | Size | Pitfalls |
|---|---|---|---|---|---|---|---|
| **W8b** | Seed the foreign table of the honest test | `Seeded/HonestForeign.lean` | none | Appendix C `honestAt`, `seededHonestView`, `honest_seeded_all`; `honest_poly_shape` | | 400 | `honest_seeded` needs no `allowed`; the foreign step does (`joint_allowed`). The book machine must not read foreign cells; check `Lazy.book_local`. |
| **X5t** | Honest tape | `HonestSlot/Tape.lean` | W8b | as X4t for `honestTest` | | 400 | |
| **X5d** | Book machine | `HonestSlot/Direct.lean` | X5t | machine whose run equals `observeBook sid E Y ρ B s b v fake T k` | | 700 | Unknown normal form (`showBook`, `story`, `mode fake`): spike S4 first. |
| **X5m** | Certificate | `HonestSlot/Certificate.lean` | X5d, X4o, X4g2, X4g3, X4m1 pieces | as X4m2 | | 700 | |
| **X5f** | Assembly | `HonestSlot/Main.lean` | X4c, X5t, X5m | `honest_slot_reduces` | | 350 | |

### 3.6 Final

**F2** (integrator): replace the R1 stubs by the delivered leaves; baseline builds, `Verify.lean`
counts, `#print axioms QromOT.regev_realizes_four_way_ot = [propext, Classical.choice, Quot.sound]`.

## 4. DAG and dispatch order

```
R1 ────────────────────────────────────────────────────────────────┐
D0+D0b ──┬─> X1g ─┐                                                 │
         │        ├─> X1p1 ─┬─> X1p2 ─┐                             │
X1a ─> X1b ───────┘         ├─> X1p3 ─┼─> X1n ─┬─> X2h ─> X2f <─────┤
X1k1, X1k2, X1k3 ───────────┴─> X1p4 ─┘        │      ^             │
X2s ───────────────────────────────────────────┤   X2p, X2l, X2i, X2e
X2a ──> X2i, X3i                               ├─> X3h0 ┐
X1a + D0b ─> X2r ─> X2l ;  X3r ─> X3l          │        ├─> X3f <── X3m, X3i, X3e, X3s2
X1p1 ─> X1s1 ─> X1s2 (D0) ─> X3h2 ; X1s1 ─> X3h1 ───────┘
X4c ; X4t ─> X4d ; X4g1 ─> X4g2, X4g3 ; X4o ; (X1n, X2s, X4o) ─> X4m1 ─> X4m2 ─> X4f
W8b ─> X5t ─> X5d ─> X5m ─> X5f
```

File ownership is disjoint: `Compile/**` (X1), `Honest/**` (X2), `Sample/**` (X2a),
`Controller/**` (X3), `Reduction/**` (X4c, X4o, X4g), `Sender/**` (X4t, X4d, X4m, X4f),
`HonestSlot/**` (X5), `Seeded/HonestForeign.lean` (W8b). Only R1/F2 (integrator) touch the spine
files and the `Main.lean` stubs; only D0/D0b touch files outside `Certified/`.

Dispatch waves (five to six workers):

| Wave | Packages | D0-independent |
|---|---|---|
| 0 (integrator, now) | R1 | yes |
| 1 (now) | X1a, X1k1, X1k2, X1k3, X2s, X4c, W8b, X4g1 (after spike S3), X4t | all yes |
| 1' (on approval) | D0 + D0b (one worker) | n/a |
| 2 | X1b, X2p, X2e, X2i (after X2a), X3s1, X4d, X4o | all yes |
| 3 | X3s2, X3m, X3i, X3e, X4g2, X4g3, X5t, X1p1\*, X1p4\* | starred ones need `gather_eq_vector` (interface of D0 only) |
| 4 | X1g, X2r, X2l, X3r, X3l, X1p2, X1p3, X1s1, X5d | need D0/D0b merged |
| 5 | X1n, X1s2, X4m1, X3h1 | |
| 6 | X2h, X3h0, X3h2, X4m2, X5m | |
| 7 | X2f, X3f, X4f, X5f, then F2 | |

## 5. Critical path and risks

Critical path: **D0/D0b approval → X1b → X1p1 → X1p2/X1p3 → X1n → X2h → X2f**, and in parallel
**X4g1 → X4g2 → X4m2 → X4f → (X5m → X5f)**. The second chain is longer and riskier. X1n is the
junction: X2h, X3h0, X4m1 and X5m all wait for it, so the X1p packages deserve the strongest
workers.

| # | Risk | Likelihood / impact | Mitigation |
|---|---|---|---|
| 1 | Public statement must change (`realL`), and audited files must change (D0, D0b). | Certain / blocks X2, X3 | Decide Q2 and new Q7 now. R1 is already elaborated. |
| 2 | Coherent gate for twelve purposes, two tables and two overlays (X4g1/X4g2). | Medium / high | Spike S3. W7b's `exists_cleanQuery` covers the polynomial part. |
| 3 | `Compiled.vector` exactness and growth bookkeeping (X1b). | Medium / high (everything waits) | Spike S2, model on `wordLoop_ppt`. |
| 4 | Honest-slot normal form (`showBook`/`story`) may not be a `play` of a simple model. | Medium / medium | Spike S4 before dispatching X5d. |
| 5 | Extraction as a word program (candidate count, product scores, tie order). | Medium / medium | Spike S5; D0 fixes order. |
| 6 | Other choice-defined values in executable paths that the certificate observes off the live path. I grepped `Reads`, `Check`, `Reply`, `Wire`, `Inspect`, `SimReads`, `Action`, `Controller`, `Simulator`, `Schedule`, `Native`, `Extract`, `BankWrite` and found only `invFun`, `equivFin`, `toList`, `argmax`. Classical `if` on decidable-in-principle propositions is harmless. | Low / high | X2s/X3s1 workers report any `Classical`-valued default they meet. |
| 7 | Exact sampling of `init` (Q3) depends on X2a. | Low / medium | If one draw is not exact, use `CertifiedResample.reboot` on the certified family (generic) and charge the error in `close_of_tests`. |
| 8 | Slot leaves are stated for general `E` and ports but need concrete port facts. | Certain / low | X4f/X5f restate at `FourWay.encoding`; `slots_reduce` is adjusted by the integrator. |
| 9 | Elaboration cost with dependent ports. | Certain / low | Options block; give `N`, `M`, `LA` explicitly. |

## 6. Spikes (each at most one day, before the packages they guard)

| Id | Question | Done when |
|---|---|---|
| S1 (done here) | Is the stated honest certificate provable? Does the lowered spine typecheck? | Appendices A and B |
| S2 | Does `iterateWith_of_bounded_growth` give `Compiled.vector` with an exact `BitCode.pi` word? | `Compiled.vector` proved for `Y = Bits m` and a `pure` body |
| S3 | Do `CleanXor.Family`, `Plan`, `run_lent`, `guarded_ppt` apply to the four-way address layout? | a clean circuit for one purpose plus one overlay cell, with the run equality against `xorGate` |
| S4 | What machine does `observeBook` run? | a statement `observeBook … = B.run Y ρ` (with `sorry`) that elaborates, or a decision to re-derive the honest test from `plainReal sid ∅` |
| S5 | Is `Reads.inspect`/`extract` polynomial as written for `shape k`? | explicit bound on `candidates` and an elaborated `Compiled` statement |
| S6 | D0b dry run: how far does adding `decode` ripple? | `lake build QromOT.Grouped` on a scratch worktree |
| S7 | Vertical slice of X2: certificate fields for the read-free activations (`.read i`, party inputs) with `MemoryCode` | `IsOraclePPTOn` of `qWordHandleDep` restricted to those requests |

## 7. Questions for the author

- **Q2 (extended).** D0 as before, plus D0b: may `Encoding` gain an explicit `decode` with
  `decode_answer`, replacing `Function.invFun` in `Native`, `Action`, `Mount`, `Resolve`?
- **Q7 (new).** The public theorem must be about the elementary family `realL`
  (`lowerProtocol` of `E.real`) and the lowered controller, exactly as the binary theorem is about
  `CertifiedRealExec.lowerProtocol`. Execution laws are equal (`run_realL`, `run_simulatorL`).
  Is this acceptable?

## Appendix A. `honest_certificate` is false (elaborated, no `sorry`)

Scratch source: `audit2/Refute.lean`. Axioms: `propext, Classical.choice, Quot.sound`.

```lean
import QromOT.Grouped.Certified
import QromOT.Efficiency.Simulator.Link.Elementary
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open OracleComp (QueriesSatisfy)
open scoped Classical

theorem qs_left {J α β : Type} {S : J → Type} {p : ℕ ⊕ J → Prop}
    {X : ProbOracleComp S α} {K : α → ProbOracleComp S β}
    (h : QueriesSatisfy p (X >>= K)) : QueriesSatisfy p X := by
  induction X using ProbOracleComp.induction with
  | pure => exact .pure _
  | sample_bind n k ih =>
    rw [ProbOracleComp.sample_unifFin] at h ⊢
    obtain ⟨hq, hk⟩ := QueriesSatisfy.liftBind_iff.mp h
    exact QueriesSatisfy.liftBind_iff.mpr ⟨hq, fun r => ih r (hk r)⟩
  | query_bind q k ih =>
    obtain ⟨hq, hk⟩ := QueriesSatisfy.liftBind_iff.mp h
    exact QueriesSatisfy.liftBind_iff.mpr ⟨hq, fun r => ih r (hk r)⟩

theorem vector_head {P : Params} {S : Shape P} {α : Type} (m : ℕ) (hm : 0 < m)
    (f : Fin m → S.Code α) : ∃ K, Reads.vector m f = f ⟨0, hm⟩ >>= K := by
  cases m with
  | zero => omega
  | succ m => exact ⟨_, rfl⟩

variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

theorem width_gt (k : ℕ) :
    3 < (encoding (Sid := Sid) k).address.width + (encoding (Sid := Sid) k).width := by
  have h : (encoding (Sid := Sid) k).address.width = _ := addressCode_width Sid k
  have h4 : BitCode.tagWidth 12 = 4 := by decide
  rw [h, h4]; omega

/-- The stub `honest_certificate` is false as stated. -/
theorem honest_certificate_false (r : (shape 0).Receiver) (s : (shape 0).Sender)
    (h : Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
    ((Certified.real encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
  (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
  (DepWordInterface.lendSum partyPort.lend rawReal.lend))) : False := by
  obtain ⟨c⟩ := h
  have e := c.elementary 0 ∅ (.inr (.deliver 1)) ({r, s} : (shape 0).Memory)
  obtain ⟨K, hK⟩ := vector_head (S := shape 0) (Fintype.card (shape 0).G)
    (Fintype.card_pos (α := Fin 1))
    (fun i => Reads.firstGroup r ((Fintype.equivFin (shape 0).G).symm i))
  change QueriesSatisfy IsElementaryReq (ProbOracleComp.simulate (Quantum.GlobalPort.component _)
    (ProbOracleComp.simulate ((encoding (Sid := Sid) 0).read sid 1)
      ((Reads.vector _ (fun i => Reads.firstGroup r ((Fintype.equivFin (shape 0).G).symm i)) >>= _) >>= _ >>= _))) at e
  rw [hK] at e
  unfold Reads.firstGroup Reads.fetch Reads.get at e
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, bind_assoc] at e
  unfold Encoding.read at e
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, bind_assoc] at e
  have e1 := qs_left e
  simp only [Quantum.GlobalPort.component] at e1
  exact (Nat.not_le_of_gt (width_gt (Sid := Sid) 0))
    (QromOT.BatchOT.Global.CertifiedSimElementary.elementary_arity
      ((QueriesSatisfy.liftBind_iff.mp e1).1))
end QromOT.BatchOT.Grouped.Lattice.FourWay
```

## Appendix B. Lowered spine (elaborated; R1)

Scratch source: `audit2/Lowered.lean`. No `sorry`.

```lean
import QromOT.Grouped.Certified
import QromOT.Efficiency.Execution.Real
import QromOT.Efficiency.Simulator.Link.LowerExec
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
variable (port : SetupPort E)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
variable (party : PartyPort)
variable (raw : RawPort realNetwork) (iraw : RawPort idealNetwork)
  (rwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (shape k).Schedule)
    (RoutedNetR (OTOutput (batch k).Output) (Option (shape k).Message))))
  (iwords : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (Sim.Back (shape k)))
    (RoutedNetR (OTOutput (batch k).Output) Sim.Reply)))

/-- The elementary real family: constant-XOR loads are replaced by X flips. -/
def realL : Computational.Global.Family (deployment E sid port)
    (boundary (LA := LA) external party) realNetwork where
  reg k _ := (E k).Scratch
  protocol k := QromOT.BatchOT.Global.CertifiedRealExec.lowerProtocol ((E k).real sid (enc k) (key k))

/-- The elementary controller. -/
def controllerL (k : ℕ) : (E k).Controller sid :=
  QromOT.BatchOT.Global.CertifiedSimLowerExec.lowerScoped ((E k).controller sid (enc k) (key k))

def simulatorL (A : Computational.Global.Adversary (deployment E sid port)
    (boundary (LA := LA) external party) realNetwork) :
    Computational.Global.Adversary (deployment E sid port)
    (boundary (LA := LA) external party) idealNetwork :=
  fun k => Global.AuthenticatedAbsorb.compSim (A k) (controllerL E sid k)

theorem run_realL (A) (C)
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (k : ℕ) (z : List Bool) :
    Computational.Global.run (setup E sid port) (realL E sid port (LA := LA) external party) A C Z k z =
    Computational.Global.run (setup E sid port) (real E sid port (LA := LA) external party) A C Z k z :=
  QromOT.BatchOT.Global.CertifiedRealExec.exec_eq ((E k).real sid (enc k) (key k)) (E k).setup (A k) C (Z k) k z

theorem run_simulatorL (A) (C)
    (Z : Computational.Global.Tester (deployment E sid port) (boundary (LA := LA) external party) C)
    (k : ℕ) (z : List Bool) :
    Computational.Global.run (setup E sid port) (ideal E sid port (LA := LA) external party)
      (simulatorL E sid port external party A) C Z k z =
    Computational.Global.run (setup E sid port) (ideal E sid port (LA := LA) external party)
      (simulator E sid port external party A) C Z k z :=
  QromOT.BatchOT.Global.CertifiedSimLowerExec.exec_eq ((E k).controller sid (enc k) (key k)) (A k) (E k).setup
    ((E k).ideal sid) C (Z k) k z

/-- The corrected honest-certificate statement. -/
def HonestCertL (port : SetupPort E) (party : PartyPort) (raw : RawPort realNetwork) : Prop :=
  Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
    ((realL E sid port (LA := LA) external party).protocol k) k C)
  port.words (party.words.sum raw.words) port.lend
  (DepWordInterface.lendSum party.lend raw.lend))

/-- The corrected controller-certificate type. -/
abbrev ControllerCertL := DepQPTCertificate
    (fun k C => (Quantum.GlobalPort.routeAccess (controllerL E sid k)) k C)
    ((idealRouted (LA := LA) external party iraw iwords).words.sum port.words)
    (realRouted (LA := LA) external party raw rwords).words
    (DepWordInterface.lendSum (idealRouted (LA := LA) external party iraw iwords).lend port.lend)
    (realRouted (LA := LA) external party raw rwords).lend

open DepWordInterface in
theorem simulatorL_eligible
    (A : Computational.Global.Adversary (deployment E sid port)
      (boundary (LA := LA) external party) realNetwork)
    (hA : (source E sid port (LA := LA) external party raw rwords).Eligible A)
    (s : ControllerCertL E sid port external party raw iraw rwords iwords)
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
        (controllerL E sid p.secParam)) p.secParam p.corrupted).State),
      ((s.codec p.secParam p.corrupted).enc st).length ≤ size p) :
    (target E sid port (LA := LA) external party iraw iwords).Eligible
      (simulatorL E sid port external party A) := by
  obtain ⟨⟨a⟩,-⟩ := hA
  exact ⟨⟨QromOT.BatchOT.Global.CertifiedGlobalComp.certificate (d := deployment E sid port) (N := realNetwork) (M := idealNetwork) A
    (fun k => controllerL E sid k)
    (realRouted (LA := LA) external party raw rwords)
    (idealRouted (LA := LA) external party iraw iwords) a s norm cardCost cap fits size hsize bounded⟩, trivial⟩

end QromOT.BatchOT.Grouped.Lattice.Certified
```

## Appendix C. Leaf and package interfaces (elaborated with `sorry`)

C.1 is appended to the file of Appendix B (before its final `end`); scratch source `audit2/Leaves.lean`.

```lean
/-! ## X2 interfaces -/
open FourWay

/-- X2-shape: a network activation of the elementary real machine (rfl). -/
theorem realL_net (k : ℕ) (C : Finset (Fin 2)) (q : (shape k).Schedule) (st : (shape k).Memory) :
    (((Quantum.GlobalPort.bindTarget
      ((realL E sid port (LA := LA) external party).protocol k) k C).handle (.inr q)).run st) =
    ProbOracleComp.simulate (Quantum.GlobalPort.component _)
      (ProbOracleComp.simulate
        (QromOT.BatchOT.Global.CertifiedSimLower.replace QromOT.BatchOT.Global.BasisGates.load)
        (ProbOracleComp.simulate ((E k).read sid (active q)) (network C q st))) := rfl

/-- X2-shape: a party activation is pure (rfl). -/
theorem realL_party (k : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput (batch k))
    (st : (shape k).Memory) :
    (((Quantum.GlobalPort.bindTarget
      ((realL E sid port (LA := LA) external party).protocol k) k C).handle (.inl (i, x))).run st) =
    pure (Shape.party C i x st) := rfl

/-- X2: the state code and its uniform facts (owned by X2-S). -/
structure MemoryCode where
  code : ∀ k, BitCode (shape k).Memory
  width : QromOT.BatchOT.Global.CertifiedPartyUniform.HasWidth code
  valid : QromOT.BatchOT.Global.CertifiedPartyUniform.HasValidation code
  dflt : ∀ k, (shape k).Memory
  dflt_ppt : ComputableInPolyTime
    (fun k => QromOT.BatchOT.Global.CertifiedNetworkPorts.word (code k) (dflt k)) encUnary encBits

end QromOT.BatchOT.Grouped.Lattice.Certified

namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open Turing.MultiTapeTM DepWordInterface
open scoped Classical
variable {Sid : Type} [Global.Session Sid] [DecidableEq Sid] (sid : Sid)
variable {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

/-- Corrected L2. -/
theorem honest_certificateL : Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
    ((realL encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
  (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
  (DepWordInterface.lendSum partyPort.lend rawReal.lend)) := sorry

/-- Corrected L3. -/
def controller_certificateL :
    ControllerCertL encoding sid setupPort (LA := LA) external partyPort rawReal rawIdeal
      routedReal routedIdeal := sorry

theorem controller_boundedL : ∃ size : PPTParam 2 → ℕ,
    PolyBounded (fun p => (encPPTParam 2 p).length) size ∧
    ∀ (p : PPTParam 2) (st : ((Quantum.GlobalPort.routeAccess
        (controllerL (encoding (Sid := Sid)) sid p.secParam)) p.secParam p.corrupted).State),
      (((controller_certificateL sid external).codec p.secParam p.corrupted).enc st).length ≤
        size p := sorry

/-- Corrected public statement. -/
theorem gaussian_global_four_way_otL
    {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap)
    (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise) :
    Nonempty (DepQPTCertificate (fun k C => Quantum.GlobalPort.bindTarget
        ((realL encoding sid setupPort (LA := LA) external partyPort).protocol k) k C)
      (setupPort (Sid := Sid)).words (partyPort.words.sum rawReal.words) (setupPort (Sid := Sid)).lend
      (DepWordInterface.lendSum partyPort.lend rawReal.lend)) ∧
    Computational.Global.EmulatesOn (setup encoding sid setupPort)
      (source encoding sid setupPort (LA := LA) external partyPort rawReal routedReal)
      (target encoding sid setupPort (LA := LA) external partyPort rawIdeal routedIdeal)
      (realL encoding sid setupPort (LA := LA) external partyPort)
      (ideal encoding sid setupPort (LA := LA) external partyPort) := sorry
end QromOT.BatchOT.Grouped.Lattice.FourWay
```

C.2: scratch source `audit2/Interfaces.lean`.

```lean
import QromOT.Grouped.Certified
import QromOT.Efficiency.Execution.OneReadLink
import QromOT.Efficiency.Simulator.WordStage
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-! ## (a) X4/X5 closing lemma: a hosted closed machine is a QPT word test -/
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.Global.CertifiedPrefix (closedWords emptyLend)
open Turing.MultiTapeTM

section Closed
variable {J : ℕ → Type} {L R : ∀ k, J k → Type} {O : ℕ → Type} [∀ k, Wires (O k)]
  {Z : DepQEnvironmentOn L R} {a : QuantumAdvice}
  {M : (k : ℕ) → Finset (Fin 0) → QMachine (O k) (fun _ : Empty => Empty)
    OracleSpec.empty (L k) (R k)}

theorem closed_test (boot : ∀ k, List Bool → ProbComp (M k ∅).State)
    (project : List Bool → List Bool)
    (h : (Z.linkInput M ∅ boot project).IsQPTWithAdvice closedWords emptyLend a) :
    ∃ T : ℕ → List Bool → Game, IsQPTWithAdvice a encBool T ∧
      ∀ k w, T k w = ({M k ∅ with init := boot k w} : QMachine _ _ _ _ _).run
        (Z k (project w)) (Z.init k (project w)) := sorry
end Closed

/-! ## (b) X1: compiled grouped codes over an abstract fetch -/
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open FS.Growing FourWay

/-- The address word a fetch program receives: purpose tag, input code, zero padding
(`setupEntry` without the answer part). -/
def fetchWord (k : ℕ) (x : (shape k).Address) : List Bool :=
  List.ofFn ((@encoding Unit formatSession k).address.enc ((), x))

/-- The answer word a fetch program returns: the purpose's answer code, unpadded. -/
def valueWord (k : ℕ) (x : (shape k).Address) (v : (shape k).Value x) : List Bool :=
  word (answerCode k x.1) v

/-- A uniform word implementation of typed table reads over the operations `Op`, for the
index family `α` (parameter `κ a`; the index may carry a state word such as a seeded table). -/
structure Fetcher (Op : Type) [DecidableEq Op] {α : Type} (i : α ↪ List Bool) (κ : α → ℕ) where
  typed : ∀ a (x : (shape (κ a)).Address), FunctionOracleComp Op ((shape (κ a)).Value x)
  run : α × List Bool → FunctionOracleComp Op (List Bool)
  ppt : IsOraclePPTOn (encProd i encBits) encBits run
  exact : ∀ a x, run (a, fetchWord (κ a) x) = valueWord (κ a) x <$> typed a x

variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ)

/-- Reindexing a fetcher along a polynomial-time map of indices. -/
def Fetcher.comap {β : Type} (j : β ↪ List Bool) (f : β → α)
    (hf : ComputableInPolyTime f j i) : Fetcher Op j (fun b => κ (f b)) where
  typed b x := F.typed (f b) x
  run p := F.run (f p.1, p.2)
  ppt := sorry
  exact b x := F.exact (f b) x

/-- The typed interpretation of a grouped code under a fetcher. -/
def Fetcher.interp (a : α) {β : Type} (p : (shape (κ a)).Code β) : FunctionOracleComp Op β :=
  ProbOracleComp.simulate (F.typed a) p

/-- A compiled family of grouped codes. -/
abbrev Compiled {Y : α → Type} (code : (a : α) → BitCode (Y a))
    (p : (a : α) → (shape (κ a)).Code (Y a)) :=
  WordStage (Op := Op) i code (fun a => F.interp a (p a))

/-- One fetch, compiled. -/
def Compiled.fetch (hκ : ComputableInPolyTime κ i encUnary) (d : Purpose)
    (x : (a : α) → (shape (κ a)).Input d)
    (hx : ComputableInPolyTime (fun a => word (inputCode (κ a) d) (x a)) i encBits) :
    Compiled F (fun a => answerCode (κ a) d) (fun a => Reads.fetch (shape (κ a)) d (x a)) := sorry

/-- Sequencing: the continuation is compiled over the index extended by the first result. -/
def Compiled.bind {Y Z : α → Type} {cy : (a : α) → BitCode (Y a)} {cz : (a : α) → BitCode (Z a)}
    {p : (a : α) → (shape (κ a)).Code (Y a)} (hp : Compiled F cy p)
    (q : (a : α) → Y a → (shape (κ a)).Code (Z a))
    (raw : α × List Bool → FunctionOracleComp Op (List Bool))
    (hraw : IsOraclePPTOn (encProd i encBits) encBits raw)
    (hex : ∀ a y, raw (a, word (cy a) y) = word (cz a) <$> F.interp a (q a y)) :
    Compiled F cz (fun a => p a >>= q a) := sorry

/-- A vector of compiled codes in index order (`Reads.vector`): the body is compiled over the
index extended by the unary position. -/
def Compiled.vector {Y : α → Type} (code : (a : α) → BitCode (Y a)) (m : α → ℕ)
    (hm : ComputableInPolyTime m i encUnary)
    (width : ComputableInPolyTime (fun a => (code a).width) i encUnary)
    (p : (a : α) → ℕ → (shape (κ a)).Code (Y a))
    (body : WordStage (Op := Op) (encProd i encUnary) (fun b : α × ℕ => code b.1)
      (fun b => F.interp b.1 (p b.1 b.2))) :
    Compiled F (fun a => (code a).pi (m a))
      (fun a => Reads.vector (m a) (fun j => p a j)) := sorry
end QromOT.BatchOT.Grouped.Lattice.Certified

/-! ## (c) W8b: the honest column test with the foreign table seeded -/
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

def honestAt (Y : E.CallerProgram W Bool) (ρ : Device W Ref) (fake : Bool) (B : Base S Sid) :
    Switch.View S :=
  Switch.mix (S.senderCoins enc).eval fun s => Switch.mix (S.receiverCoins key).eval fun r =>
    Switch.initial r (S.bits.symm 0) fun T k _ =>
      PublicRun.observeBook sid E Y ρ B s r.choice r.matrix fake T k

def seededHonestView (G : D' → Base S Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (fake : Bool) : Switch.View S :=
  Switch.mix (𝒰 D') fun c => honestAt E sid enc key Y ρ fake (G c)

theorem honest_seeded_all (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (ok : E.allowed sid ∅ Y) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (hH : FoolsLocal (2 * (Q + honestReads S)) H) (hG : FoolsLocal (2 * Q) G)
    (fake : Bool) (A : Finset S.A) (a : S.A) (C : Switch.Challenge S) :
    seededTest H key (seededHonestView E sid enc key G Y ρ fake) A a C =
      Switch.test key (E.honestView sid enc key Y ρ fake) A a C := sorry
end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
```
