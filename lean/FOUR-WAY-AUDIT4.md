# Four-way QPT certificate: fourth audit

Audited at `8b67e37` (branch `audit4`). Companion to `FOUR-WAY-AUDIT.md`, `FOUR-WAY-PLAN2.md`,
`FOUR-WAY-PLAN3.md`. Nothing outside `lean/audit/a4/` and this file was changed.

| Scratch | Content | Status |
|---|---|---|
| `audit/a4/Modulus.lean` | `state_modulus`, `boot_modulus` (sender) | proved, axioms clean; a `normalize` variant timed out and is not claimed (1.1) |

Worker results used here and not re-checked by me: X4w `50044e6` (`entryPair_words`,
`static_modulus`, honest namespace) and X4b `910b7a7` (`stateEnc_modulus`, `boot_modulus`).

Statements in section 3 are written against the current tree and the D0 branch `72fe91b`.
They were **not elaborated**: the D0 branch changes `Shape.lean` and needs a full rebuild, which
I did not run (RAM). Names were read from the sources.

## 0. Summary

1. **Blocker (new).** The slot certificates `senderCert` and `honestCert` cannot be completed as
   designed. Every state word of both reduction machines contains the least irreducible binary
   moduli `modulusBits (fieldWidth k d)`. So `SenderWords.static`, `SenderWords.boot`,
   `TableWords.static`, `HonestWords.boot`, and the certificate fields `init`, `normalize`,
   `handle` built from them, each imply a uniform polynomial-time construction of those moduli
   from unary `k`. That is not provable with known mathematics. It is not refutable either, so
   nothing is "false"; the two `*_machine_closed` theorems are true statements with a hypothesis
   nobody can discharge.
2. **Ruling.** Store the descriptor banks (modulus and coefficients) as plain unvalidated words
   in the state and define the machine's table and gate parameter from the stored words
   (the binary development's `Efficiency/Sampling/Lookup.lean`). Feed the moduli through the
   non-uniform `side` word. Advice-relative normalization alone does not work.
3. The two protocol certificates (`honest_certificateL`, `controller_certificateL`) do not touch
   seeded hashes and are not affected.
4. `SenderWords.pair` is true (proved by X4w). `StepWords.party` and `StepWords.net` are true as
   stated; the pay/fin decomposition is sound.
5. Apart from item 1 the slot certificates certify the machines of the run equalities, and the
   restated leaves have no vacuous hypothesis.
6. On the D0 branch X1g′ is already done (`Fetcher.orders`). Remaining after D0 approval:
   X2r, X3r, X1s2, X3h2, X2f, X3f, F2.

## 1. Soundness of the open hypotheses

### 1.1 The moduli (blocker)

Chain, read from the sources:

- `stateEnc k st` begins with `staticEnc k (toStatic st) = TableView.enc Sid (Static.view _)`
  (`Sender/CertificateAux/Codec.lean`; the same definitions in `HonestSlot/CertificateAux/Codec.lean`).
- `TableView.data a` contains `bankOf (localQuery a.k a.m a.seed)` (`Reduction/Table.lean`).
- `localQuery = addressQuery ..`, and `addressQuery hw a b c = ((a, b), (seededQuery hw b c).2)`
  with `seededQuery hw b c = ((w, b), (modulusBits w, coefficients))`
  (`Efficiency/Oracle/Hash/{QueryAddress,Coherent}.lean`).
- `modulusBits w = (leastIrreducibleCode (2 ^ (w + 1)) w).bits` (cslib `BinaryFieldTable.lean`).
  The only polynomial-time lemma, `computableInPolyTime_leastIrreducibleCode`, takes the bound in
  unary, so it costs `2 ^ (w + 1)`. `fieldWidth k d = max 1 (max inputWidth answerWidth)` grows
  with `k`. `Seeded/ForeignPoly.lean` already says "the modulus word is the only advice".

A polynomial-time search would need the least irreducible polynomial of degree `w` to lie within
`poly(w)` of `X ^ w`. That is a conjecture; the proved gap bounds are exponential.

Machine-checked on `audit4` (`audit/a4/Modulus.lean`):

```lean
theorem state_modulus (f : ∀ k, SenderState Sid k)
    (h : ComputableInPolyTime (fun k => stateEnc Sid k (f k)) encUnary encBits) (d : Purpose) :
    ComputableInPolyTime (fun k => Cslib.BinaryField.modulusBits (fieldWidth k d)) encUnary encBits
theorem boot_modulus (W : SenderWords Sid) (d : Purpose) : (same conclusion)
```

Both compiled with axioms `propext, Classical.choice, Quot.sound`. `state_modulus` says that
**any** uniform polynomial-time family of sender state words yields the moduli, so no choice of
boot, default state or normalization helps while the codec is `stateEnc`.
The same statement for the certificate's `normalize` map (`enc ∘ decode` at the input `[]`,
i.e. `state_modulus` at `f k = stateDecode Sid k []`) was **not** checked: the term timed out at
`whnf` twice (1.6M heartbeats) and I removed it from the scratch file. It is an argument, backed by
the two checked `rfl` examples `(senderCodec Sid k).enc = stateEnc Sid k` and
`(senderCodec Sid k).decode = stateDecode Sid k`. The committed scratch file is the checked file
minus that one declaration; it was not re-run after the deletion.

Where the certificate hits it (`Sender/Certificate.lean`, `senderCert`):

| Field | Source | Hits the wall |
|---|---|---|
| `init` | `boot_ppt W` at input `[]` | yes (`W.boot`) |
| `normalize` | `norm_ppt .. W` | yes (`W.static`; by argument, see above) |
| `handle` | `handle_ppt .. W` | yes (every branch re-encodes the state through `W.static`) |
| `hboot` (`SlotCore`) | `boot_ppt W` | yes |
| `lendCard`, `growth`, `preserve`, `elementary`, `bounded` | proved | no |

`honestCert` has the same codec layout and the same three fields.

### 1.2 Ruling on the two proposed fixes

**(a) Advice-relative normalization: rejected.** `DepQPTCertificate.init`, `.normalize` and
`.handle` are functions of `(PPTParam, request word, state word)` only. There is no advice
channel after boot. As long as `enc` of a state contains the moduli, these three fields compute
them. An advice-relative `static` cannot be plugged into `normalize`.

**(b) Plain stored words (X4b's proposal): accepted, with one condition.** The typed semantics
of the machine must be *defined from the stored words*. If the state keeps typed seeds and
carries the modulus as an extra unvalidated field that the typed handlers ignore, `handle`
exactness fails on states whose stored modulus is wrong, because the certificate quantifies over
all state words. With the table defined as the decoding of `seedWord (bank, fetchWord k x)` and
the gate parameter built from the stored banks, the word programs are exact on every state by
definition.

**Run equality.** `SenderGateAt.run` and `HonestMachineAt.run` quantify over `k`, the tape `t`
and the sample `x` only, at the input `slotInput z side c k (tapeWord t) x`. `side` is a field of
the same structure, chosen by the prover. Take `side k` = the current side word extended by the
24 true modulus words (12 local, 12 foreign), of polynomial length by `length_modulusBits`. On
these inputs the stored bank is `localBank k t.seed`, and `seedWord_local` (proved,
`Reduction/TableAux/Words.lean`) gives the old seeded table. Inputs with a wrong side word are
never used.

**Binary precedent.** `Efficiency/Sampling/Lookup.lean`: "An arbitrary list of query descriptors
defines total replies on typed addresses. This avoids a uniform construction of the irreducible
polynomial and a test for its validity." `sender_implementation`
(`Efficiency/Sampling/Certificate.lean`) passes `nativeBank .. (bankSeedTape .. t)` as the input
word through a non-uniform code with a length bound only (`a.modulus`).

### 1.3 Minimal change set

No change to the public theorem, the slot leaves, `SenderGateMachine`, `HonestMachine`,
`tableFetch_orders`, `NetIndex`, or any X1 program.

| Id | Files | Change |
|---|---|---|
| **R-T** | `Reduction/Table.lean`, `Reduction/Gate/BudgetAux/View.lean` | `TableView`: fields `m m' seed foreign` become `loc for : TableWords.Bank`. `table := overlay cache (overlay patch (bankTable k loc))` with `bankTable` the decoding of `seedWord`. `data` is a projection, `tableWord_fetch` holds by definition. Add `TableView.ofSeeds` and `ofSeeds_table` (from `seedWord_local`). `viewParam` reads `a.loc`, `a.for`; `viewParam_foreignRows` restated at `ofSeeds`. |
| **R-S** | `Sender/MachineAux/Boot.lean`, `Sender/Machine.lean`, `Sender/CertificateAux/{Codec,Words,Boot}.lean`, `Sender/Final.lean` | `SenderState` same field swap; handlers unchanged (they already go through `st.view` and `st.param`). `tapeState` stores the banks. `Static := Bank × Bank × patch`; decoding is reparsing. `bootFrom` copies the moduli from the side part. `SenderWords` keeps `pair` and a `boot` that is now provable; `static` is deleted. `side` and `side_poly` gain the moduli. `senderMachine_gate_at` re-proved through `ofSeeds`. |
| **R-H** | `HonestSlot/MachineAux/State.lean`, `HonestSlot/Machine.lean`, `HonestSlot/CertificateAux/{Codec,Words}.lean`, `HonestSlot/Final.lean` | The same edits. `TableWords.static` is deleted. `honestMachine_run` takes a length fact on `side` (`length_formatWord`); it changes with the side word. |

Guard: normalization should still check the descriptor widths `(a, b)` and the word lengths
against `k` (computable from `inputWidth`, `answerWidth`). Only the modulus *value* is not
validated. Store the patch as `setupEntry` cells, like the cache, so `cacheNorm_ppt` is reused.

Estimate: 1.0k to 1.3k changed lines. R-T first (one worker, shared), then R-S and R-H in
parallel. X4w-static, X4b-boot and the boot/static part of X5w stop now; `entryPair_words` and
the `StepWords` work are kept.

### 1.4 The other clauses

| Clause | Quantification | Verdict |
|---|---|---|
| `SenderWords.pair`, `TableWords.pair` | exact on canonical `setupEntry k e` only; `pair` free elsewhere | True. `setupEntry k ⟨x, v⟩` is the address word followed by the answer word padded to `answerSize k`; `entryPair` is `(fetchWord, valueWord)`. Split at the address width, cut to the purpose's answer width. Proved by X4w. |
| `staticNorm` | all words | Definition is `staticEnc ∘ staticDecode` with a `partialInv` decoder. Membership in the range requires recognizing the true modulus. Unprovable (1.1); deleted by R-S/R-H. |
| `entryPair` | | Injective (`entryPair_injective`); `lookup_pairs` matches `dlookup`. No issue. |
| `SenderWords.boot`, `HonestWords.boot` | all input words | Unprovable now (1.1). After R-S/R-H: total function, fixed-width tape split at the format read in unary from the side word, `challengeOf ∘ assembleWord`, `tapePatch` over `rowList`, `indexList`. I expect it to be true; it is real work (key generation from the tape coins). |
| `StepWords.party` | all request words, canonical live words | True as stated. The party step reads only the live data. |
| `StepWords.net` | canonical live, reply and payload words; `pay` total on all words | True as stated. `answerWith` uses `payVal` only in the case `.last σ M` with an empty payload cache, at the index `((pick fake σ M).2, (c.getD r).2, corr s b v (c.getD r).2 (pick fake σ M).1)`. `σ, M` come from `ask q clock`, `s, b, v, c` from the live word, `r` from the reply word. So `pay` is a function of the schedule, live and reply words, and `fin` needs one payload word. In every other case `pay` is arbitrary and `fin` ignores the payload word. |

The network branch runs the reply program on every activation, also when the reply is cached.
This is harmless: the fetcher is the classical `tableFetch`, which issues no oracle call.

## 2. Spot-audit of the slot certificates

| Question | Result |
|---|---|
| Same family | `Sender/Final.lean`: `Mach := senderFamily G sid p`, `cert := senderCert G sid p ..`, and the run clause is stated for `senderMachine G sid p 0 k ∅` by `show`, so the three are definitionally the same machine. `HonestSlot/Final.lean`: `Mach := fun k C => honestMachine G sid w fake k C`, `cert := honestCert G sid w fake ..`, `run := honestMachine_run G sid w fake ..`. |
| Same boot | Sender: `boot := fun k w => pure (bootFrom Sid k w)`, `hboot := boot_ppt W`, and the run rewrites with `bootFrom_input`. Honest: `honestBoot` in `boot`, `honest_hboot` and `honestMachine_run`. The certificate's own `init` is the boot at `[]`. |
| `IsOraclePPTOn`, joint law and query order | The slot machines are closed (`closedWords`, `emptyLend`): no import calls. Classical branches are `pure` word maps or compiled programs over `tableFetch`, which is stateless and call-free. The only device operations are the compiled gate plan of an evaluation, one plan per evaluation, in the plan's own order. No `gather` order is observable. |
| `elementary` | `family_elementary` is proved, not assumed: four branches are `pure`, the evaluation is `Plan.elementary`. Gate arity is bounded by the compiled plan for every parameter, so this survives R-T (arbitrary descriptor words). |
| Growth | `growth Sid p r = 4 * (4 * wire.width + 3) * |r|`, linear in the request word; `step_preserve` is proved from any encoded state. Only programming grows the state. Unaffected by R-S apart from the static part, which never grows. |
| Scratch | `sender_scratch`, `honest_scratch` bound `G.work` at the true seeds for caches up to `limit`. After R-T the register width `Fin (p.eval k)` is still fixed by `k`; the guarded issue must stay total for descriptor words of the wrong size. Check this when R-T lands (width guard in 1.3). |
| Leaves from the machines | `sender_slot_reducesC_of_machine` and `honest_slot_of_machine` are proved. `SenderGateMachine` and `HonestMachine` are `∀ q limit, poly → poly → cost bounds → Nonempty (..At ..)`; the budgets exist by `slot_budget`, so the implication is used at a real instance. |
| Unsatisfiable hypotheses | `hcap`, `control` are discharged in `regev_realizes_four_way_ot` by `n_ppt.polynomiallyBounded` and `List.length_ofFn`. `hA`, `hZ`, `hz` come from `emulates_of_testsL`. None is contradictory. The only undischargeable hypotheses are `W : SenderWords Sid` and `H : ∀ fake, HonestWords Sid fake` (section 1). |

## 3. Remaining plan to the public theorem

### 3.1 What D0 already gives (`72fe91b`)

- `Reads.gather (e : ι ≃ Fin m) f` carries its enumeration; `Reads.gather_eq_vector`.
- `Fetcher.gathersAt`, **`Fetcher.orders (F) : F.Orders`** for every fetcher. X1g′ is done.
- `Shape.enumG`, `enumA`, `enumI`, `enumCheck`; `enumProd`; `Shape.cands`; `enumIndex`.
- `Slice.writes e v = A.assignments v (List.ofFn e.symm)` (bank writes in a fixed order).
- `extract c anchor e = ((candidateList c anchor e).argmax (score c anchor)).getD 0`.
- D0b: `E.decode`, `encoding_decode_word`, and

```lean
theorem encoding_decode_ppt (d : Purpose) :
    ∃ f : SizedWord → List Bool, ComputableInPolyTime f encSizedWord encBits ∧
      ∀ k (x : (shape k).Input d) (y : Fin (encoding (Sid := Sid) k).width → Bool),
        f (k, List.ofFn y) = word (answerCode k d) ((encoding (Sid := Sid) k).decode ⟨d, x⟩ y)
```

### 3.2 Packages

| Id | Goal | Owned path | Depends | Size |
|---|---|---|---|---|
| **R-T, R-S, R-H** | Section 1.3 | as listed | none (D0-free) | 1.0k to 1.3k |
| **X4b′** | `SenderWords.boot` at the new codec | `Sender/BootWords.lean` | R-S | 500 |
| **X5w′** | `HonestWords.boot`, `StepWords` | `HonestSlot/Words*.lean` | R-H (boot); none (step) | 600 |
| **X3h1** | Branch `C = {1}` (running) | `Controller/Receiver.lean` | | |
| **X2r** | `honestFetch` | `Honest/Fetch.lean` | D0b | 350 |
| **X3r** | `simFetch` | `Controller/Fetch.lean` | D0b | 300 |
| **X1s2** | `Compiled.inspect`, `Compiled.extract` | `Compile/Programs/Inspect.lean` | D0 | 700 |
| **X3h2** | Branch `C = {0}` | `Controller/Sender.lean` | X1s2, D0 (`writes`) | 700 |
| **X2f** | `honest_certificateL` | `Honest/Main.lean` | X2r | 80 |
| **X3f** | `controller_certificateL`, `controller_boundedL` | `Controller/Main.lean` | X3r, X3h1, X3h2 | 250 |
| **F2** | Replace the five stubs, baseline build, `Verify.lean`, axioms | integrator | all | 100 |

### 3.3 Interfaces (written, not elaborated)

```lean
-- X2r, Honest/Fetch.lean
def honestFetch : HonestFetcher Sid            -- typed := honestTyped sid
theorem honestFetch_typed : (honestFetch sid).typed = honestTyped sid   -- rfl

-- X3r, Controller/Fetch.lean
def simFetch : SimFetcher Sid                  -- typed := simTyped sid
theorem simFetch_typed : (simFetch sid).typed = simTyped sid            -- rfl
```

`Fetcher.exact` is an equality of oracle programs: `run (a, fetchWord (κ a) x)` must issue the
same device operations and the same port query as the lowered typed read, then return
`valueWord` of `E.decode` of the measured register. That last step is `encoding_decode_ppt`.

```lean
-- X2f, Honest/Main.lean (honest_cert_fit moves in from audit/a3/FitHonest.lean)
theorem honest_certificateL : Nonempty (DepQPTCertificate ..) :=
  ⟨honest_cert_fit sid external
    (honest_handle sid external (honestFetch sid) (honestFetch_typed sid)
      (Compiled.network ((honestFetch sid).comap callEnc netIndex netIndex_ppt)
        (((honestFetch sid).orders).comap _ _ _) call_k (fun x => x.1.corrupted) call_C
        netSched netSched_ppt netMem netMem_ppt))⟩

-- X1s2, Compile/Programs/Inspect.lean, for every F and hF : F.Orders
def Compiled.extract ..  -- code: bitsCode (label (κ a)); typed: extract c anchor (shape _).cands
def Compiled.inspect ..  -- over Compiled.split, Compiled.publicKeys (X1s1)

-- X3h2, Controller/Sender.lean
theorem sender_branch_cert (F : SimFetcher Sid) (hF : F.typed = simTyped sid) (hO : F.Orders) :
    ControllerBranchPPT encoding sid setupPort external partyPort rawReal rawIdeal routedReal
      routedIdeal (fun _ => Fin.valEmbedding) {0}     -- by single_branch .. (StepStage ..)

-- X3f, Controller/Main.lean
def controller_certificateL : ControllerCertL .. where
  codec := controllerCodec encoding sid
  handle := controller_handle_from_cases ..
    (passive_branch_cert sid external (simFetch sid) (simFetch_typed sid) (simFetch sid).orders)
    (sender_branch_cert ..) (receiver_branch_cert ..) full_branch_ppt
  init := controller_initL ..; normalize := controller_normalize ..
  lendCard := controller_lendCard ..; growth := controllerGrowth
  preserve := controller_preserve ..; elementary := controller_elementary ..
theorem controller_boundedL := controllerCodec_boundedL ..
```

`controller_boundedL` mentions `(controller_certificateL sid external).codec`, so
`controller_certificateL` must stay a transparent `def` with `codec := controllerCodec ..`.

### 3.4 Dispatch (six workers)

| When | Workers |
|---|---|
| Now, D0-free | 1: R-T. 2: X5w′ `StepWords` (kept). 3: X3h1 (running). 4 to 6 free; give one to drafting X4b′'s key-generation word maps against the *tape word* only (independent of the codec). |
| After R-T | 1: R-S then X4b′. 2: R-H then X5w′ boot. |
| After D0 approval | 3: X2r then X2f. 4: X3r. 5: X1s2. 6: X3h2 skeleton with `Compiled.extract`, `Compiled.inspect` as arguments (PLAN3 rule), then plug. |
| Last | X3f, F2 (integrator). |

Critical path by work: R-T → R-S → X4b′ and, in parallel, X1s2 → X3h2 → X3f. Critical path by
decision: D0/D0b approval (Q2), unchanged.

## 4. Questions for the author

- **Q2 (still open):** approve D0 and D0b.
- **Q9 (new):** the reduction machines hold the hash moduli as unvalidated advice words, as the
  binary proof does. The public theorem is unchanged. Acceptable?
