# Four-way QPT certificate: fifth audit (milestone)

**Verdict: yes-with-caveats.** `bb3d970` meets the handoff target in substance. The public
statement has the same shape, hypothesis and control interface as the binary theorem, the axioms
are clean, and `Verify.lean` passes. The caveats are two statement-level substitutions that need
the author's sign-off (Q1, Q7), source edits below the theorem (Q2), and one acceptance command
I did not run (`lake build`, by instruction).

Audited: worktree `agent-a7e7b08d00f2478a7`, commit `bb3d970`, clean (`git status` empty before
and after). Nothing in the worktree was edited or built. Scratch files and raw Lean output are in
`C:\Users\peter\AppData\Local\Temp\claude\s\785406446066\scratchpad\audit5\`
(`A1`, `A2`, `A3` `.lean`/`.out`, `Verify.out`, `hashes.txt`, `recheck.txt`).

Marking used below: **[Lean]** = I ran Lean and saw the output; **[read]** = verified by reading
source or diff only.

## 1. What was checked and how

| Check | Result | How |
|---|---|---|
| Type of `QromOT.regev_realizes_four_way_ot`, `gaussian_global_four_way_ot`, `regev_realizes_ot`, `gaussian_global_ot` | Same shape clause by clause (section 2) | [Lean] `A1.out`, `A2.out` |
| Hypothesis identical to binary | `QuantumAdviceDecisionLWE FS.Growing.n FS.Growing.samples FS.Growing.width FS.Growing.Regev.gaussianNoise` in both (`pp.fullNames`); equality by `rfl` | [Lean] |
| `Profile.all` on both sides | `source`, `target` are `@[reducible]` and unfold to `Global.Profile.all (realRouted …)` / `(idealRouted …)` | [Lean] `#print` |
| Simulator order, environment transfer, closeness | Unfolded `EmulatesOn`/`Witness` by hand and re-derived `∀ A, Eligible A → ∃ S, Eligible S ∧ (∀ C Z, Tests → Tests) ∧ (∀ C Z, Tests → AdviceClose …)` from the theorem | [Lean] `A2.lean` example, no error |
| `realL`, `ideal`, `setup` are what they claim | `realL.protocol k = lowerProtocol ((encoding k).real sid (enc k) (key k))`, `ideal.protocol k = (encoding k).ideal sid`, `setup k = (encoding k).setup`, all `rfl` | [Lean] |
| Same control interface as binary | `(boundary RegevInstance.control partyPort).control = RegevInstance.control` by `rfl`; the theorem is stated with `open Global.RegevInstance (ControlLend control)` and discharges `hcap`/`control` with the same two terms as the binary theorem | [Lean] + [read] `Theorem.lean:72`, `QromOT/Theorem.lean` |
| `run_realL`, `run_simulatorL` | Proved, axioms clean; statement is equality of `Global.run` for every `A C Z k z` | [Lean] |
| Axioms of the two theorems, `honest_certificateL`, `controller_certificateL`, `controller_boundedL`, `sender_machine`, `honest_machine`, `slots_reduce`, `emulates_of_testsL`, `sender_slot_reducesC`, `honest_slot_reducesC`, `Reduces.of_mixture`, `charge_negligible'`, `gaussian_reduction`, `gaussian_execution`, `four_reduction` | all `[propext, Classical.choice, Quot.sound]` | [Lean] |
| `lake env lean -DwarningAsError=true Verify.lean` | exit 0. `PASS 1782 OT and 927 CSLib modules, 79653 declarations`; 41 axiom reports, all the three allowed axioms; both four-way signatures printed; instantiation at `BitString w` elaborates | [Lean] `Verify.out` |
| Forbidden constructs in `lean/QromOT` | None. `sorry`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque`, `admit`, `@[extern]`: zero code hits (two prose hits: `Concrete/Decoding/Numerics.lean:10` says it avoids `native_decide`; "admit" as an English word). Also none of `skipKernelTC`, `debug.*`, `ofReduceBool`, `trustCompiler`, `run_cmd`, `#eval`, `macro_rules`, `syntax`, `elab_rules`. One `decreasing_by` (`Sender/CertificateAux/Growth.lean:41`, ordinary). | [read] grep |
| Shadowed complexity notions | No local `def`/`abbrev`/`notation` named `IsPPTOn`, `IsOraclePPTOn`, `ComputableInPolyTime`, `DepQPTCertificate`, `EmulatesOn`, `PolynomiallyBounded`, `Negligible`, `IsQPTWithAdvice`, `QuantumAdviceDecisionLWE` in `QromOT` | [read] grep |
| CSLib pin | `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` unchanged since `810f975`; `.lake/packages/cslib-frontier` at `349fa59…`, clean | [read] git |
| Binary theorem preserved | `git diff 810f975 bb3d970 -- lean/QromOT/Theorem.lean lean/QromOT/Regev lean/QromOT/Efficiency lean/QromOT/Global lean/QromOT/Security` is empty | [read] git |
| Per-context reduction preserved | `LatticeGlobal.lean`, `LatticeExecution.lean` not in the diff; `gaussian_reduction`, `gaussian_execution` print with the handoff's statement text; `four_reduction` now quantifies over `eG eC` (more general) | [Lean] + [read] |
| Unlowered `real` has no certificate | Adapted `audit/Refute.lean` to D0 (`Fintype.equivFin (shape 0).G` → `(shape 0).enumG`); `honest_certificate_false` compiles, axioms clean | [Lean] `A3.lean` |
| Build freshness (no rebuild) | 1783/1783 modules have `.olean`. For 1765 the source hash recorded in the Lake `.trace` equals `Lake.computeTextFileHash` of the current file. 18 were restored from Lake's artifact cache (synthetic trace, no source hash). I re-elaborated those 18 from source into scratch: all elaborate. | [Lean] `hashes.txt`, `recheck.txt` |

## 2. Statement comparison

Binary (`QromOT/Theorem.lean`) and four-way (`QromOT/Grouped/Certified/Theorem.lean:72`), as
printed by Lean:

| Clause | Binary | Four-way | Verdict |
|---|---|---|---|
| Binders | `{Sid} [Session Sid] [DecidableEq Sid] (sid)` | same | equal |
| Hypothesis | `QuantumAdviceDecisionLWE n samples width Regev.gaussianNoise` | same term | equal [Lean, `rfl`] |
| Conjunct 1 | `Nonempty (DepQPTCertificate (bindTarget (explicitReal … control (data sid)).protocol) setup words, exported party+net words, lends)` | `Nonempty (DepQPTCertificate (bindTarget (realL encoding sid setupPort control partyPort).protocol) setupPort.words (partyPort.words.sum rawReal.words) setupPort.lend (lendSum …))` | same structure; family differs (finding F1) |
| Conjunct 2 | `EmulatesOn setup source target explicitReal ideal` | `EmulatesOn (setup …) (source …) (target …) (realL …) (ideal …)` | same structure |
| Profiles | `Profile.all (realRouted …)`, `Profile.all (idealRouted …)` | `Profile.all (realRouted …)`, `Profile.all (idealRouted …)` | equal |
| Deployment | positions `Position Sid 2`, `held sid 2`, owner `Position.party`, programmable request/reply | same fields (`Family.lean` vs `Efficiency/Setup/Deployment.lean`) | equal [read] |
| Setup | `nativeSetup` | `resource 2 E.answer E.address.dec` (`Native.lean`, "the same CSLib programmable resource") | same kind [read] |
| Ideal | wrapped batch OT | `ProgrammableRO.wrap … (functionality P)` with `BatchState`, `inputStep`, `backdoorStep` | same functionality type [Lean `#print`] |

`EmulatesOn G p t X F := ∀ A, p.Eligible A → ∃ S, Witness G p t X F A S`, with
`Witness = {eligible : t.Eligible S; carry : ∀ C Z, p.Tests A C Z → t.Tests S C Z; close : ∀ C Z, p.Tests A C Z → AdviceClose (run G X A C Z) (run G F S C Z)}` and
`AdviceClose x y := ∀ z, PolynomiallyBounded (|z k|) → Negligible (advantage (x k (z k)) (y k (z k)))`.
So the simulator is fixed before `C`, `Z`, `z`; admitted environments carry over; outputs are
computationally close. These are CSLib definitions at the unchanged pin.

No hypothesis beyond `hard` remains in the public theorem. `TestTime`, caller budgets, encoding
obligations, reply caps and simulator eligibility do not appear in it. The general theorem
`gaussian_global_four_way_ot` has exactly the binary `gaussian_global_ot` binders
(`hcap`, `control`, `hard`).

Vacuity: none found. The only structures in the statement are CSLib's. The concrete objects
(`encoding`, `setupPort`, `partyPort`, `rawReal`, `routedReal`, `rawIdeal`, `routedIdeal`) are
definitions, not hypotheses. Word replies are polynomially capped (`exports_fit`, `imports_fit`,
`routed_fit`, `setup_reply_le`: one bit). The honest certificate and the two slot certificates are
built over these same interfaces, so the interfaces admit certified machines. I did not prove that
a non-trivial adversary is eligible; the binary theorem has the same gap.

## 3. Findings, ranked

### F1 (medium, statement). Both conjuncts are about `realL`, not `real`

- Where: `Certified/Theorem.lean:45,72`; `Certified/Lowered.lean:53` (`realL`), `:72` (`run_realL`).
- Evidence [Lean]:
  - `realL.protocol k = CertifiedRealExec.lowerProtocol ((encoding k).real sid (enc k) (key k))` by `rfl`.
  - `run_realL : Global.run (setup …) (realL …) A C Z k z = Global.run (setup …) (real …) A C Z k z`, for every `A C Z k z`, axioms clean. It says what the README says.
  - From the public theorem and `run_realL` I derived, in six lines with no new lemma,
    `EmulatesOn (setup …) (source …) (target …) (real …) (ideal …)` for the **unlowered** family
    (`A2.lean`, third example; elaborates).
  - A certificate for the unlowered family is impossible: `honest_certificate_false` (adapted
    `audit/Refute.lean`, `A3.lean`) derives `False` from it. Cause: `Native.lean:58` loads the
    address with one `xorConstGate` on `address.width + width > 3` wires; `DepQPTCertificate.elementary`
    caps gate arity at three.
- Binary precedent [read]: `explicitReal` is `HonestQPTSeed.sampled`, which is
  `lowerProtocol (rawProtocol …)` with a sampled `init` (`Efficiency/Honest/SeedProtocol.lean:35-42`).
  So the binary theorem is also about a lowered family, and in addition about a sampled-tape
  variant that is only close to the original. The four-way substitute is tighter: equality of
  execution laws, no sampling error.
- Consequence: the emulation claim transfers to `real` exactly. Only the QPT certificate is for
  the gate-decomposed machine, which is the only machine that can have one. The README sentence
  is accurate. The corollary for `real` is not stated anywhere in the tree.

### F2 (medium, handoff wording). `TestTime`/`Implemented` are bypassed, not discharged

- Where: `Certified/Reduces.lean:20` (`Reduces`), `:31` (`charge_negligible'`);
  `LatticeExecution.lean:94` (`gaussian_execution` still takes `TestTime (actualTests …)`).
- Evidence [Lean]/[read]: the public theorem goes `slots_reduce → Reduces → charge_negligible' → emulates_of_testsL`.
  Nothing in `Certified/` proves `TestTime` or `Implemented` for an actual test
  (`Implemented` occurs only in `Reduces.lean` and `Context/Word.lean`). `gaussian_execution` is
  unchanged and unused by the final theorem.
- Consequence: the handoff sentence "the final public statement should discharge `TestTime` …
  internally" is met in the sense that the public statement has no such hypothesis. The handoff's
  first milestone ("prove `Implemented` for its `wordTest`", exact equality on every word) is not
  met and is not needed. See Q1.

### F3 (medium, scope). D0/D0b edited 25 audited files below the theorem

- Where: `git diff 810f975 bb3d970 -- lean/QromOT/Grouped` excluding `Certified/`: 25 files,
  about 290 changed lines. Main ones: `Reads.lean` (`gather`), `BankWrite.lean` (`writes`),
  `Extract.lean` (`extract`), `Shape.lean` (four `enum*` fields, `Shape.four` arguments,
  `Shape.binary`), `Native.lean`/`Action.lean`/`Mount.lean`/`Resolve.lean` (`decode`).
- Evidence [read]: every change replaces a choice-defined order or value by an explicit one.
  Theorems became more general (`four_reduction`, `benchmark_*` now for all `eG eC`) or kept
  their text. Two public signatures are weaker or different:
  `Resolve.finite` (`Resolve.lean:20`) now needs `[∀ x, Nonempty (S.Value x)]`;
  `Shape.binary` (`Shape.lean:97`) is `noncomputable` with `enumCheck := Fintype.equivFin _`
  (`:111`), so the grouped binary instance still has a choice-defined check order.
- Consequence: the protocol the theorem is about is the handoff protocol with its previously
  unspecified read/write orders fixed to index order. No security statement lost content.
  The grouped *binary* shape could not be certified without a further edit; no claim is made for it.
  See Q2.

### F4 (low, evidence). `lake build Checks QromOT.Grouped QromOT.Theorem` was not run by me

- I was told not to build. Evidence short of a build: section 1, last row. 18 modules
  (`Honest/Fetch*`, `Controller/Fetch*`, `Compile/Programs/Inspect*`, `Reduction/Closed`,
  `Honest/StateAux/Slot`, `Instance/SetupAux/Words`, `Compile/Kernel/{LayoutAux/Words,LinearAux/Mix}`)
  have cache-restored artifacts whose trace records no source hash. All 18 elaborate from the
  current source against the built dependencies [Lean]. Byte comparison of my scratch `.olean`
  with the built one is not meaningful (no module setup passed), so I do not claim it.
- Consequence: residual risk is that a cached artifact differs from its source. Lake matched it
  by dependency hash, so I consider this unlikely. `lake build --no-build Checks QromOT.Grouped QromOT.Theorem`
  from `lean/` would close it without compiling anything.

### F5 (low, docs). Stale "stub"/"open"/"work in progress" text

- `QromOT/Grouped/Certified.lean:75` "Work in progress toward …".
- `Certified/Sender/Main.lean:8` and `Certified/HonestSlot/Main.lean:9` "one remaining obligation … (STUB …)".
- `Certified/Sender/BootWords.lean:17,45` "**Not yet proved**", "(X4b′, open)"; `Certified/Sender/Final.lean:23,138` likewise.
- `README.md:85` "The grouped proof supplies no QPT certificates for these tests or the simulator."
  and `README.md:96` "See the QPT certificate handoff for the remaining efficiency proofs."
- All of these are now proved (`sender_machine`, `honest_machine`, `bootWord` have clean axioms [Lean]).
  Consequence: a reader will think the result is conditional.

### F6 (low). Deprecation warnings

- `Compile/Programs/Inspect.lean:163,166`, `InspectAux/Extract.lean:205,206`, `InspectAux/Writes.lean:51`
  use `if_pos`/`if_neg` (deprecated). They fail only under `-DwarningAsError=true`, which the
  acceptance checks apply to `Verify.lean` only. I checked 18 modules this way, not the whole tree.

### F7 (info). `audit/` scratch files are stale

- `audit/Refute.lean` names `Fintype.equivFin (shape 0).G`, which D0 removed from `gather`; I did
  not run the original, only the adapted copy. `audit/a4/Modulus.lean` is known not to compile.
  Neither is in the `lean_lib`. Either fix or delete them, or say so in the audit docs.

### F8 (info). Limits shared with the binary theorem

- `Sid` is one fixed finite type for all `k` (`Session Sid` extends `Fintype`); session words are
  constants in the PPT proofs (`Honest/Fetch.lean`, `ComputableInPolyTime.const (word Session.wire sid)`).
- `gaussian_reduction` needs `2 ≤ k`; absorbed asymptotically.
- The protocol draws its noise from uniform bit tapes (`enc`, `key`, `LatticeParams.lean:111-112`);
  the assumption is on the untruncated Gaussian. Same as binary.

## 4. Spot-audit of the QPT machinery (task item 5)

All by [read], except that every theorem named is under the clean-axiom closure checked in
section 1 [Lean].

- The predicates are CSLib's, unchanged: `ComputableInPolyTime` is a finite-state binary
  multi-tape machine with polynomially bounded time and space in the *encoded input length*
  (`MultiTape/PolyTime.lean:62`); `IsPPTOn` and `IsOraclePPTOn` are one finite machine with clock
  `c * (|input| + 1) ^ d`, and `IsOraclePPTOn` demands equality of the joint run with *every*
  stateful oracle (`Probabilistic/Oracle.lean:64`). There is no cost model in `QromOT` that could
  make steps free.
- Input encodings carry the security parameter in unary (`encPPTParam 2`, `encUnary`,
  `encEnvParam`), so bounds are polynomial in `k` and the word, not in a constant.
- `Honest/Fetch.lean`: `honestRun` is one load / stamped evaluation / measure / unload of the
  register word, cut to the purpose's answer width. `honestRun_ppt` composes real word maps
  (`bitsAppend`, `bitsReplicate`, `encoding_gate_ppt`, `fetchWidth_ppt`) and the binary
  `SimQPT.simulator_read_ppt`. `honestRun_exact` is an equality of oracle programs on fetch
  words and uses D0b's `decode` (`valueWord_decode`). `Controller/Fetch.lean` has the same shape.
- `Sender/BootProof.lean`, `HonestSlot/BootProof.lean`: `bootWord`/`honestBootWords` state
  `ComputableInPolyTime (fun (k, w) => stateEnc k (bootFrom k w)) (encProd encUnary encBits) encBits`,
  proved by an explicit word function (`bootFn`, `bootW`) plus equality (`bootFn_eq`, `bootW_eq`).
  The finite case split `slotSel` ranges over `Slots = A × Finset A × A` with `A = Layout.Digit`,
  a type independent of `k`, so it is a constant-size branch, not a hidden exponential one.
- `Compile/Programs/Inspect.lean`: `Compiled.inspect` is built from `Compiled.check`,
  `Compiled.ite`, `Compiled.allLabels` and a word map `someW` with `someW_ppt`, for every fetcher
  with `F.Orders`.
- Slot machines (`Sender/Assembly.lean:62`, `SlotCore` in `Sender/AssemblyAux/Common.lean:175`):
  a `DepQPTCertificate` for a closed family, an `IsPPTOn` boot, a reply bound, and a run equality
  per `k`, tape and sample. `SenderGateMachine` is `∀ q limit, poly → poly → cost bounds → Nonempty …`
  and is used at budgets that exist (`slot_budget`/`caller_budget`).

I found nothing degenerate. I did not read the roughly 43k lines of `Certified/` in full.

## 5. Recommendations on the open questions

| Q | Recommendation | Reason |
|---|---|---|
| **Q1** `Reduces` | **Approve** | `Reduces g` is exactly what the assumption consumes: a QPT word test with quantum advice `a`, classical advice `z` of polynomial length, and advantage domination up to a negligible `ε`. `QuantumAdviceIndistinguishable` already quantifies over `a`, `T` and (through `Game.WithClassicalAdvice`) every polynomial-length `z` [Lean `#print`]. `Implemented.reduces` shows it is weaker than `Implemented`; `charge_negligible'` shows it suffices. The binary proof also stops at closeness plus tape fixing. Tell the user plainly that `TestTime` is bypassed, not proved (F2). |
| **Q2** D0/D0b | **Approve** | The old orders were `Trunc.out`/`Finset.toList`/`invFun` values that no uniform machine can be proved to follow, and that no theorem could depend on. The new definitions are refinements; theorems kept their text or became more general. Verify's `Nonempty ((shape k).Encoding Sid)` example still elaborates [Lean]. Mention to the user: `Shape.four` has two new arguments, `Resolve.finite` needs `Nonempty`, `Shape.binary` is noncomputable and keeps a choice-defined check order (F3). |
| **Q3** certify `E.real` directly | **Approve** | It is stronger than the binary route: no sampled-tape variant and no bridging error. `init` is certified exactly (`honest_certificateL` is a full `DepQPTCertificate`, axioms clean). |
| **Q7** `realL` instead of `real` | **Approve-with-change** | Honest substitute (F1): execution laws are equal, emulation for `real` follows in six lines, a certificate for `real` is provably impossible, and the binary theorem does the same and more. Change: add the corollary `EmulatesOn … (real …) (ideal …)` next to the public theorem (the proof is in `A2.lean`) and add it to `Verify.lean`, so the claim about the original protocol is a checked statement rather than a README sentence. |
| **Q8** restated slot leaves | **Approve** | Internal lemmas only. `hcap`/`control` are the binders of `gaussian_global_four_way_ot`, identical to binary `gaussian_global_ot`, and the public theorem discharges them with the same terms as binary. The specialization to the concrete instance loses nothing the public theorem states. |
| **Q9** moduli as advice words | **Approve** | The side word is `sideWord (q k) slots (trueMods Sid k)`: the budget in unary, a constant-width slot code and 24 modulus words of length at most `gateWidth + 1`; `sideWord_poly` proves polynomial length (`Sender/Final.lean`). It enters only as part of the classical advice `z` of `Reduces`, which the assumption allows. It is not available to the honest machine, the controller or the simulator: their certificates are `DepQPTCertificate`/`Eligible`, which have no advice channel, and they are proved with clean axioms. "Unvalidated" only makes the reduction machine total on all state words; the run equality (`SenderGateAt.run`) is stated at the true side word, so no hypothesis is vacuous. This is standard non-uniform reduction against a non-uniform assumption, and the binary proof does the same (`Efficiency/Sampling/Lookup.lean`). |

## 6. What the README and docs should say

1. State the three substitutions in one place: (a) the certificate is for the gate-decomposed
   family `realL`, and a certificate for `real` cannot exist; (b) emulation holds for `real` as
   well (cite the corollary once added); (c) the LWE step uses `Reduces`, and
   `gaussian_execution`/`TestTime` are not used by the final theorem.
2. Remove or rewrite `README.md:85` and `:96`, and the stale comments listed in F5.
3. In the "Binary and four-way batch OT" section, note that `Shape.four`, `four_reduction` and
   `benchmark_*` now take the group and check enumerations, and that `Encoding` has an explicit
   `decode`.
4. Say that the reductions to LWE are non-uniform: they use polynomial-length classical advice
   (fixed tapes, budgets, 24 irreducible moduli) and the caller's quantum advice. The honest
   party and the simulator are uniform.
5. `FOUR-WAY-QPT.md` still reads as an open task. Add a status line pointing to the theorem.
6. Update the declaration count (the handoff quotes 1,524 OT modules and 72,346 declarations;
   `Verify.lean` now prints 1782 OT modules and 79653 declarations).

## 7. Not checked

- No `lake build` (F4).
- Whether the LWE parameters `n = k + 1`, `width = 10 + 4·clog₂(k + 2)`, `samples` make the
  assumption plausible. They are the binary theorem's parameters.
- Non-vacuity of `Eligible` (existence of a non-trivial eligible adversary).
- Proof internals beyond the files named in section 4.
