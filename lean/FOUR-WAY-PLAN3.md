# Four-way QPT certificate: third audit and plan

Audited at `f09595a` (branch `audit3`). Companion to `FOUR-WAY-AUDIT.md` and `FOUR-WAY-PLAN2.md`.
Nothing outside `lean/audit/` and this file was changed. Scratch sources are in `lean/audit/a3/`
and were checked with `lake env lean` from `lean/` against `f09595a`:

| File | Content | Status |
|---|---|---|
| `a3/WriteBudget.lean` | `caller_budget_write`, `setupPort_write`, `joint_budget`; restated slot leaves | first three proved, axioms clean; leaves are `sorry` statements |
| `a3/Mixture.lean` | `sender_mixture_aux` | proved, axioms clean |
| `a3/Gather.lean` | `NoSample`, `Fetcher.interp_table`, `Fetcher.GathersAt`, `gathersAt_table`, `tableFetch_orders`, `Compiled.gather`, `Fetcher.Orders`; X1p/X1n statements | everything up to `Orders` proved, axioms clean; program statements are `sorry` |
| `a3/FitHonest.lean` | `honest_cert_fit`: the honest certificate from the landed fields plus `handle` | proved (no `sorry`) |
| `a3/HonestIface.lean` | `honestTyped`, `honestFetch`, `honestFetch_gathers`, `honest_lower` | statements elaborate (`sorry`) |
| `a3/CtrlIface.lean` | controller state equalities, `ctrlCodec`, `ctrlCodec_length` | statements elaborate (`sorry`) |
| `a3/Ax.lean` | `#print axioms` of twenty landed results | all `[propext, Classical.choice, Quot.sound]`; the public theorem adds `sorryAx` through the five stubs only |

"Proved" below means: no `sorry`, `#print axioms` gives `propext, Classical.choice, Quot.sound`.
No statement is claimed false in this audit. Claims of the form "cannot be proved as stated"
(sections 2.2, 2.3, 2.5) are arguments, not machine-checked refutations.

## 0. Summary

1. **D0 is needed by far fewer packages than planned.** A classical table fetcher reads a
   `gather` in every order (`tableFetch_orders`, proved). If the compiled programs take the
   reading order as a hypothesis (`Fetcher.Orders`), the whole X1 program chain, X4 and X5 are
   independent of D0 and can start now. D0 then enters through one small lemma (X1g′).
   `Compiled.gather` itself is proved in `a3/Gather.lean`; X1g is a file move.
2. **Both certificates still wait on the author's decision on D0 and D0b (Q2).** The coherent
   fetchers (`honestFetch`, `simFetch`) need D0b for `run`/`exact` and D0 for the order. This
   gates `honest_certificateL`, `controller_certificateL` and so the public theorem. It is the
   only item on the critical path that is not work.
3. **`sender_mixture` and `honest_mixture` cannot be instantiated as stated.** They fix the
   classical side input of the reduction machine to the context word. The machine must also
   receive the caller's auxiliary input `z k`, the column `a k`, the hybrid set `B k` and the
   budget. `sender_mixture_aux` (proved) adds a free polynomial side input.
4. **The slot stubs must be restated.** `sender_slot_reduces` and `honest_slot_reduces` are for
   an arbitrary encoding and port and have no reply cap for the control interface, so
   `caller_budget` cannot be applied inside them. Restated forms elaborate
   (`sender_slot_reducesC`, `honest_slot_reducesC`).
5. **The write-length budget has a sound source.** `joint_budget` (proved) gives, at the concrete
   ports and from eligibility alone, the evaluation budget `T k`, the call budget `T k`, the
   write-length budget `T k * T k` in the form `clean_run` consumes, and `allowed`.
6. Everything else checked composes: the honest certificate is assembled from the landed fields
   with only `handle` open (`honest_cert_fit`).

## 1. Fit check of the landed pieces

| Question | Result | Evidence |
|---|---|---|
| X4g2 `clean_run` needs `IsCostBounded (portCost writePrice) Y limit`; `caller_budget` gives `portCost (fun _ => 1)` and `(E k).count` | Sound source exists. `port_budget_of_advice` charges any cost `c q ≤ rate` whenever the request word has at most `T k` bits. A programming request of the concrete setup port has at least one bit per cell (`setupPort_write`), so `writePrice ≤ T k` per call and `T k * T k` in total. For a general `port` this needs the hypothesis `hwrite`. | `caller_budget_write`, `joint_budget` (proved). Same argument as binary `CertifiedJointCost.budgets`. |
| Scratch of the clean machine for `limit = T k * T k` | `gate_direct` needs `G.work (cacheParam … cache) ≤ s` for caches of at most `limit` cells; `senderBudget_poly` bounds the work by a polynomial in `k` for polynomial overlay sizes. Not elaborated end to end (X5g is discharging it). | read |
| Lend order of a setup evaluation vs the frame of `gate_guarded_ppt` | Both are `Equiv.refl` on `Fin (address.width + width)` (`SetupWords.lend`). | read |
| X2p output order vs `handle` | `qWordHandleDep` returns `(reply word, state word)`; `wordStep` returns `(reply word, memory word')`. Same order. Request and reply codes are those of `partyWords batch fields` (read from the definitions; a `rfl` check of the word equalities did not finish in six minutes and was dropped). | `Certificate.lean:88`, `Honest/Party.lean` |
| X2i, X2e field forms vs `DepQPTCertificate` | Fit exactly, with `own := fun _ => Fin.valEmbedding` and `init := honest_init_codec … (fun _ _ _ => rfl)`. | `honest_cert_fit` (proved) |
| S4 `ok : E.allowed sid ∅ Y` | `joint_allowed` holds for every joint caller and every `C`, with no eligibility hypothesis. Also supplies `allowed sid {0}` for `sender_tape`. | fourth conjunct of `joint_budget` |
| `sender_mixture`, `honest_mixture` vs `closed_test` | Do not compose: see 2.3. | `sender_mixture_aux` (proved) |
| Slot stubs vs `caller_budget` | Do not compose: see 2.2. | restated leaves elaborate |
| X2h request words | `handle` receives arbitrary words; `wordStep_exact` is on canonical words. Normalize first with `Wire.party_norm.request` and `Wire.rawReal_norm.request`. | read |

## 2. Findings, ranked

### 2.1 D0 can be confined to one lemma (changes the plan)

`Reads.gather` reads in the order of `Fintype.equivFin ι`, which is `Trunc.out`. `IsOraclePPTOn`
fixes the joint law with every stateful oracle, so a coherent word program must issue its reads
in that order. For `ι = Fin (n k)` and `Fin (count k)` the order is an arbitrary sequence of
permutations and no uniform program can be proved to follow it. This is why X2h and X3h need D0.

For a fetcher whose typed reads are `pure (T a x)` the order is not observable, and the
protocol codes draw no coins. `a3/Gather.lean` proves:

```lean
def NoSample (p : S.Code β) : Prop := QueriesSatisfy (fun q : ℕ ⊕ S.Address => q.isRight = true) p
theorem Fetcher.interp_table (F) (T) (hT : ∀ a x, F.typed a x = pure (T a x)) (a) (p) (hp : NoSample p) :
    ∃ v, F.interp a p = pure v ∧ Reads.Returns (T a) p v
def Fetcher.GathersAt (F) {ι} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι)) : Prop :=
  ∀ a {β} (f : ι → (shape (κ a)).Code β), (∀ x, NoSample (f x)) →
    F.interp a (Reads.gather f) =
      (fun v => v ∘ e) <$> F.interp a (Reads.vector (Fintype.card ι) fun j => f (e.symm j))
theorem Fetcher.gathersAt_table (F) (T) (hT) (e) : F.GathersAt e
structure Fetcher.Orders (F) : Prop where
  fin : ∀ m, F.GathersAt (finEnum m)      -- G, Check, Fin P.n, I, ZMod 2
  digit : F.GathersAt digitEnum            -- A = Digit, base-two order
theorem tableFetch_orders (Sid) [Finite Op] : (tableFetch Sid Op).Orders
def Compiled.gather (F) (hm) (e) (hF : ∀ a, F.GathersAt (e a)) (code) (width) (p) (hp) (p') (hp') (body) :
    Compiled F (fun a => ((code a).pi (Fintype.card (ι a))).transfer (Equiv.arrowCongr (e a) (Equiv.refl _)))
      (fun a => Reads.gather (p a))
```

Consequences:

- X1p1 to X1p4, X1n and X1s1 are written once, for every fetcher, with the argument
  `hF : F.Orders`. They do not mention D0.
- X4m1 and X5m1 instantiate them at `tableFetch` with `tableFetch_orders`. X4 and X5 are D0-free.
- X2h and X3h0/X3h1 are written with the fetcher and its `Orders` as arguments. D0 supplies
  `honestFetch.Orders` and `simFetch.Orders` in X1g′ (statement `honestFetch_gathers` elaborates).
- D0 must use `finCongr (Fintype.card_fin m).symm` on `Fin m` (already the choice of
  `Wire.fields k .checks`) and `digitEquiv` on `Digit`.
- Still D0 in value, not only in order: `extract` (`toList.argmax`, X1s2) and `Encoding.writes`
  (`Finset.univ.toList`, the request word of `submit`, X3h2).

### 2.2 The slot stubs must be restated (statement mismatch, like F1/F2)

`sender_slot_reduces` and `honest_slot_reduces` quantify over every `E`, `port`, `party`, `raw`,
`rwords` and carry none of `normP`, `normG`, `cardP`, `cardG`, `hcap`, `fits`, `fitsI`. Their
proofs need `caller_budget`, the gate circuit of the concrete `encoding`, and `hwrite`. Restate
them at `encoding`, `setupPort`, `partyPort`, `rawReal`, `routedReal` with
`{cap} (hcap : PolynomiallyBounded cap) (control : ∀ k q r, (external.words.reply k q r).length ≤ cap k)`
(elaborated in `a3/WriteBudget.lean`). `slots_reduce` gets the same two hypotheses;
`gaussian_global_four_way_ot` has both in scope, so the public statement does not change.

### 2.3 The mixture lemmas lack the caller's side input

`closed_test` yields `T k w = ({M k ∅ with init := boot k w}).run (Z k (project w)) (Z.init k (project w))`.
`fixedCaller` fixes only `init`; the program is still `joint (A k) C (Z k) k (project w)`, so `w`
must contain `z k`. The machine also needs `a k`, `B k` (arbitrary sequences) and the tape format
parameter `q k`. `sender_mixture` passes exactly `((tapeWord t, contextWord k (c k)), x)`.
Repair: `sender_mixture_aux` (proved) with input
`((tapeWord t, (contextWord k (c k), aux k)), x)` and `aux` of polynomial length; the same edit
for `honest_mixture`. Take `q := p.eval` for a polynomial `p ≥ T` (`IsCostBounded.mono`) so the
machine computes the tape format from `k`.

### 2.4 Write-length budget

See section 1. Add `caller_budget_write` next to `caller_budget` and `setupPort_write`,
`joint_budget` to `Assembly/Caps.lean`.

### 2.5 D0b is still required for the coherent fetchers

`E.read` and `E.publicRead` return `Function.invFun (E.answer x) y` for the measured `y`, which
is arbitrary under `IsOraclePPTOn`. `Fetcher.exact` for `honestTyped` (elaborated) therefore
needs the explicit decoder. Only `run`, `ppt`, `exact` of X2r/X3r depend on it; `typed`, X2l,
X2h and X3l do not.

### 2.6 Contingency if D0/D0b are refused

Define a canonical-order, explicit-decoder protocol in `Certified/`, certify that, and prove
execution equality with `real` on live runs (the binary `Fallback*` pattern). Estimated 2k to 3k
lines; the public theorem would then be about that family. Not started.

## 3. Soundness re-check

| Risk | Result |
|---|---|
| Forbidden constructs under `Certified/` (`sorry`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque`, `admit`) | Only the five stubs. |
| Choice-defined values on executable paths | In `Certified/`: `Classical.choice` only in the existence lemmas `exists_hashes` (the machines use the explicit `polyHashes`, `polyForeign`); `Classical.ofNonempty` only inside proofs. In the audited tree: `equivFin` (`gather`), `invFun` (six sites), `toList` (`writes`), `toList.argmax` (`extract`), as in audit 2. No new site. |
| Gate arity above 3 | `honest_elementary` is proved for every encoding. The clean gate issues only compiled gate codes (`CertifiedGate` `issue` lemma, `Oracle/Gate/Dispatch.lean:30`). X3e must repeat the `read_lowerable` walk for `publicRead`; not landed. |
| Dyadic sampling | `init` fields are exact: `honest_initL`, `sim_init_ppt` (uniform bit strings; the odd-label subtype is coded by `Bits (tail k)`). Reduction boots are deterministic. |
| `IsOraclePPTOn` joint law, query order | The only order not fixed by the source text is `gather` (2.1). The reduction machines issue no import calls in classical steps and one compiled plan per evaluation. The simulator's ideal calls (`status`, `submit`, `signal`, `send`, `selected`) are sequenced by the source. |
| Statement mismatches | 2.2 and 2.3. The public theorem and the three certificate stubs are unchanged since R1. |
| `Seeded` hypotheses | `sender_tape` needs `allowed sid {0}` and the evaluation budget; `honest_tape` only the budget; `fixedHonest_lazy` needs `allowed sid ∅`. All from `joint_budget`. |

## 4. Plan for everything still open

Conventions as in `FOUR-WAY-PLAN2.md` section 3. New rule: **a package that consumes an
unlanded package takes its result as an explicit argument** of the elaborated type in
`audit/a3/`. No owned file contains `sorry`; the integrator plugs the arguments in F2. This is
what makes the waves below parallel.

### 4.0 Integrator (now)

| Id | Goal | Owned paths | Interface | Size |
|---|---|---|---|---|
| **F2a** | Restate the slot leaves and `slots_reduce`; add budgets; generalize mixtures | `Budget.lean`, `Assembly/Caps.lean`, `Slots.lean`, `Theorem.lean`, `Sender/Main.lean`, `HonestSlot/Main.lean`, `Sender/Tape.lean`, `HonestSlot/Tape.lean` | `a3/WriteBudget.lean`, `a3/Mixture.lean` | 150 |
| **X1g** | Gather | new `Compile/Gather.lean` | `a3/Gather.lean` up to `Orders.comap` (proved); add `NoSample.fetch`, nested `Compiled.gather₂` | 200 |

Coordinate F2a with the running X4f0, which owns the same assembly.

### 4.1 X1: programs (all D0-free)

All statements in `a3/Gather.lean`, section `Programs`: for every `F`, `hF : F.Orders`,
`hκ : ComputableInPolyTime κ i encUnary`, arguments given by polynomial-time code words.

| Id | Goal | Owned path | Depends | Output code | Size |
|---|---|---|---|---|---|
| **X1p1** | `firstGroup`, `start` | `Compile/Programs/Start.lean` | X1g | `(Wire.first k).prod (bvCode wb)` | 350 |
| **X1p2a** | `key`, `prepare`, `makeBody` | `Compile/Programs/Body.lean` | X1g | `Wire.body k` | 500 |
| **X1p2b** | `reply` | `Compile/Programs/Reply.lean` | X1g; `makeBody` as argument | `(Wire.response k).prod (bitsCode (label k))` | 400 |
| **X1p3** | `readPad`, `decrypt`, `check` | `Compile/Programs/Check.lean` | X1g | `option ((bitsCode (label k)).pi (rawRows k))` | 600 |
| **X1p4** | `payload`, `finish` | `Compile/Programs/Payload.lean` | X1g | `flight6`, `output` | 400 |
| **X1n** | `senderStep`, `receiverStep`, `network` | `Compile/Programs/Network.lean` | X2s; the five programs as arguments (bundle them in a structure `Programs F`) | `(Wire.realReply k).prod (memoryCodeX2.code k)` | 600 |
| **X1s1** | `split`, `publicKeys`, `unmask`, `selectedPayload` | `Compile/Programs/SimReads.lean` | X1g | | 600 |
| **X1s2** | `inspect`, `extract` | `Compile/Programs/Inspect.lean` | X1s1, **D0** | | 700 |
| **X1g′** | `Orders` of the coherent fetchers | `Compile/GatherD0.lean` | **D0**, X2r, X3r | `honestFetch_gathers` | 100 |

Each program file also proves `NoSample` of its codes (structural, as `read_lowerable`).

### 4.2 X2: honest certificate

| Id | Goal | Owned path | Depends | Interface | Size |
|---|---|---|---|---|---|
| **X2t** | Typed coherent read and lowering | `Honest/Typed.lean` | none | `honestTyped`, `honest_lower` (`a3/HonestIface.lean`), for any fetcher with `typed = honestTyped sid` | 300 |
| **X2r** | Fetcher `run`, `ppt`, `exact` | `Honest/Fetch.lean` | **D0b**, X2t | `honestFetch` | 350 |
| **X2h** | `handle` | `Honest/Handle.lean` | X2p, X2t; fetcher, `Orders` and `Compiled.network` as arguments | the `handle` hypothesis of `honest_cert_fit` | 500 |
| **X2f** | Certificate | `Honest/Main.lean` | X2h, X2r, X1g′, X1n | `honest_cert_fit` (proved) | 80 |

X2h: normalize the request word, `finite_cases` on the channel, party branch `wordStep_ppt`,
network branch `Compiled.network` over `F.comap` at index `(p, active q)`, glued by `honest_lower`.

### 4.3 X3: controller certificate

| Id | Goal | Owned path | Depends | Size |
|---|---|---|---|---|
| **X3s2** | `ctrlCodec`, `ctrlCodec_length`, state equalities (`a3/CtrlIface.lean`) | `Controller/Codec.lean` | X3s1 | 400 |
| **X3m** | Branch `C = univ` (mailbox, pure) | `Controller/Mail.lean` | X3s2 | 300 |
| **X3i** | `init` by cases on `C` (`sim_init_ppt`, `real_init_ppt`) | `Controller/Init.lean` | X3s2 | 300 |
| **X3e** | `normalize`, `lendCard`, `preserve` (growth 0), `elementary` | `Controller/Side.lean` | X3s2 | 400 |
| **X3t** | `simTyped`, ideal calls as word queries, lowering of `Sim.Code` | `Controller/Typed.lean`, `Controller/Ideal.lean` | none | 600 |
| **X3r** | `simFetch` `run`, `ppt`, `exact` | `Controller/Fetch.lean` | **D0b**, X3t | 300 |
| **X3h0** | Branch `C = ∅` (`Sim.honest`) | `Controller/Passive.lean` | X3t; fetcher, `Orders`, `Compiled.network` as arguments | 450 |
| **X3h1** | Branches with corrupt receiver | `Controller/Receiver.lean` | X3t, X1s1 | 550 |
| **X3h2** | Branch `C = {0}` | `Controller/Sender.lean` | X3t, X1s1, X1s2, **D0** | 700 |
| **X3f** | Certificate and bound | `Controller/Main.lean` | all of the above | 250 |

`controller_boundedL` follows from `ctrlCodec_length` when the certificate is built on
`ctrlCodec` (`controller_cert_fit` elaborates). Keep `ctrlCodec` a transparent `def`.

### 4.4 X4 and X5: reductions (all D0-free)

| Id | Goal | Owned path | Depends | Size |
|---|---|---|---|---|
| **X4m1** | Uniform sender machine: state `(TableView, memory)` as words, deterministic boot from `((tape, (context, aux)), x)`, run equal to `gateSender` for every tape (`QMachine.run_eq_of_map`); classical steps by `wordStep` (X2p) and `tableFetch_network` | `Sender/Machine.lean` | X4o, X4g2; `Compiled.network` as argument | 700 |
| **X4m2** | `DepQPTCertificate M closedWords (imports source) emptyLend …`, `IsDepReplyBounded`, boot `IsPPTOn`; evaluation by `view_guarded_ppt`; growth by request length (cache) | `Sender/Certificate.lean` | X4m1, X4g3 | 700 |
| **X4f** | `sender_slot_reducesC` | `Sender/Main.lean` | X4m2, F2a, X4c | 300 |
| **X5m1** | Uniform lazy machine (`honestLazy`): as X4m1 with `Lazy.lazyStep`; needs only `Compiled.reply` and `Compiled.payload` at `tableFetch` | `HonestSlot/Machine.lean` | S4, X5g; the two programs as arguments | 600 |
| **X5m2** | Certificate | `HonestSlot/Certificate.lean` | X5m1, X4g3 | 600 |
| **X5f** | `honest_slot_reducesC` | `HonestSlot/Main.lean` | X5m2, F2a | 300 |

X5 does not wait for X1n.

### 4.5 F2

Plug the arguments, replace the stubs, full baseline build, `Verify.lean`,
`#print axioms QromOT.regev_realizes_four_way_ot`.

## 5. DAG, critical path, dispatch

```
X1g ─┬─ X1p1 ─┐
     ├─ X1p2a ─ X1p2b ─┤            (arguments)
     ├─ X1p3 ──────────┼─ plug ─ X1n ─┬─ X4m1 ─ X4m2 ─ X4f ─┐
     ├─ X1p4 ──────────┘              ├─ X2h ──────────────┐ │
     └─ X1s1 ─ X3h1                   └─ X3h0              │ │
X1p2b, X1p4 ─ X5m1 ─ X5m2 ─ X5f ──────────────────────────┼─┤
X3s2 ─ X3m, X3i, X3e ; X2t ; X3t                           │ │
D0+D0b ─ X2r, X3r, X1g′, X1s2 ─ X3h2 ─ X2f, X3f ───────────┴─┴─ F2
```

Critical path by work: **X1g → X1p2a → X1p2b → (X1n) → X4m1 → X4m2 → X4f**. With arguments,
X1n, X4m1, X2h and X5m1 start before the programs land, so the real chain is
`max(X1p2a+X1p2b, X4m1+X4m2)` followed by F2. Critical path by decision: **Q2 (D0, D0b)**; after
approval X2r, X3r, X1g′, X1s2, X3h2 remain (about 2.2k lines, three workers).

Waves (six workers including the three running: D0+D0b, X5g, X4f0):

| Wave | Packages |
|---|---|
| A (now, three free) | X1g then X1p1 (one worker); X1p2a then X1p2b; X1p3 |
| B (as X5g, X4f0 end) | F2a (integrator), X1n, X4m1, X1p4, X3s2 then X3m |
| C | X4m2, X5m1, X2t then X2h, X3t, X3e, X3i |
| D | X5m2, X4f, X1s1, X3h0, X3h1 |
| E (after Q2) | X2r, X3r, X1g′, X1s2 then X3h2 |
| F | X5f, X2f, X3f, F2 |

## 6. Questions for the author

- **Q2 (unchanged, now blocking):** approve D0 (canonical enumerations in `gather`, `writes`,
  `extract`) and D0b (explicit answer decoder). Without them neither certificate can be finished;
  section 2.6 is the alternative.
- **Q8 (new):** the slot leaves and `slots_reduce` gain the hypotheses `hcap`, `control` and are
  specialized to the concrete instance. The public theorem is unchanged. Acceptable?
