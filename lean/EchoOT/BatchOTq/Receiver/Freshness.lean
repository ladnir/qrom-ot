module

public import EchoOT.BatchOTq.Protocol.Oracle
public import EchoOT.BatchOT.Model.Honest
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling

/-!
# The freshness assumption over cslib objects: `PaperFreshnessQ` (target T-fresh)

`PaperFreshnessQ P` is the old assumption `PaperFreshness`
(`lean/EchoOT/BatchOT/Receiver/Steps.lean`) restated over cslib's quantum machines, with no
`MeasuredQueries.Schedule` in it. **It is an assumption, not a theorem**: a `Prop`, which stream 1
(the compressed oracle) is to prove. `TwoLevelFreshnessQ P` restates `TwoLevelFreshness` in the
same way, with its weaker loss.

For every program `Y` with wires `WZ` against the plain oracle `ro P` that outputs a flight 1
(`Option P.Flight1`), every state `ρ` of its wires entangled with a reference, every row `i` and
every score `g ∈ [0, 1]` whose mean over a uniform target key is at most `ε`: if `Y` calls no
classical read port (`mainRead`, `bindRead`) and makes at most `q` coherent main-table queries
(`mainQuery`) on every path, then

    ∑_{(f1, s)} Pr[(ro P).runState Y ρ = (f1, s)] · freshScore P g s.1 i f1
      ≤ paperL q · (√ε + √(q / |Pad|))².

`s.1` is the main table `T` of the oracle's final state. `ro` never writes its tables, so it is the
table `T` drawn at `init`.

## Main definitions

* `Receiver.Freshness.freshScore`, `Receiver.Freshness.paperL`: copied unchanged from the old
  `Receiver/Steps.lean` (they are model-free and not vendored).
* `Receiver.Freshness.roMainCost`, `Receiver.Freshness.roReadCost`: the costs on the ports of
  `ro` that count coherent main-table queries and classical reads.
* `Receiver.Freshness.roLaw`: `(ro P).runState Y ρ` at the state type `RO.State P`.
* `Receiver.Freshness.expectedFreshScore`: the left-hand side above.
* `Receiver.PaperFreshnessQ`, `Receiver.TwoLevelFreshnessQ`: the assumptions.

## Main results

* `Receiver.Freshness.sum_roLaw_toReal`: the weights of `runState` sum to `1`, so the left-hand
  side is an expectation, with no normalisation hypothesis on `ρ`.
* `Receiver.Freshness.freshScore_nonneg`, `Receiver.Freshness.freshScore_le_one`,
  `Receiver.Freshness.expectedFreshScore_nonneg`, `Receiver.Freshness.expectedFreshScore_le_one`.

## Coherent ports only (plan v2, B1)

With free classical reads of `T` a program could read the keys at a candidate flight 1 with no
query at all (`q = 0`) and search for a flight 1 with a bad score, so the statement would be false.
The program is therefore restricted to the coherent ports, by a cost: `roReadCost` charges `1` for
`mainRead` and `bindRead` and `0` otherwise, and `IsCostBounded (portCost roReadCost) Y 0` says that
no path of `Y` calls a read port. cslib has no combinator that restricts the export interface of
a machine (checked: `Quantum/Combinators.lean` has `liftRight`, `shareRight`, `passRight`,
`routeCorrupt`, `liftSub`, `hybridWrap`, `gLiftAdversary`, none of which hides ports), so a program
typed on the coherent ports would need a port-renaming `simulate` of our own between it and `ro`.
The cost keeps `Y` a program on `ro`'s own interface and adds no new object; it is the same
mechanism as the main-query count. Reads of `Hb` are forbidden too, as plan B1 says, although
they would be harmless (`Hb` is independent of `T`); in the corrupt-receiver world the honest
sender makes no read before it processes flight 1, so the flight-1 prefix uses neither.

## Faithfulness to the old `PaperFreshness`

The old statement: for every `Schedule p` on `P.Addr` with work register `P.Work Z`, every
`ψ` with `‖ψ‖ = 1`, every `out : M → Option P.Flight1`, row `i`, `g ∈ [0, 1]` and `ε` with the mean
hypothesis,

    𝔼 T, ∑ m, ‖branch (P.gate T) ψ p m‖² · freshScore P g T i (out m)
      ≤ paperL (queries p) · (√ε + √(queries p / |Pad|))².

The map:

* **schedule `p` ↦ the program `Y`.** A slot of `p` (prepare, then one query of `P.gate T`) is a
  `mainQuery` call of `Y`, which applies the XOR gate of `mainFun P T`: decode the address, then
  the same encoding `P.gate T` (`Oracle/Layout.lean`; strings that code no address answer the
  constant `0`, independent of `T`). The schedule's isometries and measured emissions are `Y`'s
  device operations.
* **`ψ`, `‖ψ‖ = 1` ↦ `ρ : DeviceState (Wires.card WZ) Ref Unit`.** A `DeviceState` carries a
  density matrix with unit trace (`IsDensityMatrix`), and `runState` is a `PMF`: its weights sum to
  `1` (`sum_roLaw_toReal`). So no normalisation hypothesis is needed. `ρ` may be mixed and
  entangled with a reference; it is independent of the oracle, which `ro` draws at `init`.
* **`out m` ↦ the output of `Y`.** The old outcome `m` and the function `out` become the program's
  return value; `freshScore` is read at it.
* **`queries p` ↦ the budget `q`,** with `IsCostBounded (portCost roMainCost) Y q`: at most `q`
  `mainQuery` calls on every path. The bound is monotone in `q` (`paperL` is monotone on `ℕ`), so
  a budget is the same as the exact count of a schedule padded to `q` slots.
* **`𝔼 T, ∑ m, ‖branch‖² ·` ↦ `∑ x, (roLaw Y ρ x).toReal ·`,** where
  `roLaw Y ρ = (ro P).runState Y ρ`. `runState` draws
  `(T, Hb)` uniformly at `init` (`RO.init`), runs `Y`, and keeps the final state; the weight of a
  path is the product of its Born weights and of the probabilities of `Y`'s private samples. The
  score reads `T` from the final state, which is the initial `T` since `ro` has no write port.

Where the new statement differs, and why each difference is justified:

* **Classical randomness and adaptivity in `Y`.** `Y` may draw private samples and choose its next
  operation, its next query and the number of its queries from earlier samples and measurement
  outcomes. A schedule already measures, and adapts its isometries to the measured history; its
  private coins are measurements of ancillas prepared in `|+⟩`, which the work register and `ψ`
  provide. A sample is thus a measured ancilla, and the left-hand side is linear in the law of the
  samples, so the class of programs is the class of schedules. What is new is a path-dependent
  number of queries; the paper covers it: "Variable-length prefixes can be padded by controlled
  identity queries" (line 2404). A mixed `ρ` with a reference is a convex combination of pure
  states, or a pure state on a larger register (the reference, untouched); eq. (4) is stated for
  any initial state independent of the oracle, and its loss does not depend on the register size.
* **Bind queries are free, against a uniform `Hb`.** In the old proof the flight-1 stage was
  turned into a schedule with `Hb` fixed (`A.flight1.toSchedule Hb`), so the packet-hash gate was
  one of the schedule's own unitaries and was never counted. Here `Hb` is uniform and independent
  of `T` and of `ρ`. Conditioned on `Hb`, every `bindQuery` is a fixed unitary independent of `T`,
  i.e. one of the program's own gates; the conditional statement is the old one, and the bound does
  not depend on `Hb`, so averaging over `Hb` gives the new one. Equally, eq. (4) only needs the
  prefix's other resources to be independent of the oracle `H` (line 2301).
* **No classical reads.** See above. The old schedule had no read port either: the old statement
  had no oracle access but the coherent `P.gate T` slots.
* **Stronger in the register only.** The old work register was `P.Work Z` for a finite `Z`; here
  it is any `Wires WZ` and any finite reference `Ref`. Both are finite-dimensional, and the loss is
  independent of the dimension.

Nothing in the new statement is weaker than the old one, informally (this translation is not
proved here): every schedule with `‖ψ‖ = 1` is a program `Y`, with the schedule's register
embedded in qubit wires (addresses by `code P.Addr`), its isometries extended to unitaries, its
emissions as unitaries onto ancilla wires in `|0⟩` (part of `ρ`) followed by measurements, and
each slot a `mainQuery`; the law of `(out, T)` is the same, so `PaperFreshnessQ` gives the old
`PaperFreshness`.

## Check against the paper (`mr19-one-row-qrom.tex`)

* **Eq. (4), lines 2298–2405.** A quantum prefix makes at most `Q` queries to an independent random
  oracle `H` before outputting an ordered pair `t`; its initial state is independent of `H`; a
  continuation that accepts with probability `p` may keep querying `H`. Then `p ≤ L_Q p_emb` with
  `L_0 = 1`, `L_Q = (4Q − 2)(1 + Q(Q − 1))` (`paperL`). Only prefix queries are counted (line 2315),
  and variable-length prefixes are padded (line 2404). Here the prefix is `Y`, its queries are
  `mainQuery` calls, its output is the flight 1 (whose key and pad components are the two inner
  addresses), and the continuation is the score test `freshScore`, a function of the output and of
  `T` (the paper's continuation may query `H`; reading `T` at the keys is such a continuation).
* **Line 6449**, after the outer-cell Fourier test (lines 4620–4633) and the sibling-sector bound
  (lines 6400–6436): `√s ≤ √L_i (σ_pair + √(o / 2⁵⁷⁶))`, `s` the mean squared minimum distance.
  Squared, `s ≤ L_i (σ_pair + √(o / |Pad|))²`. The new statement is this with `ε = σ_pair²` (the
  mean hypothesis on `g`, "fix the public setup": it holds for every `A, D_U`), `o ≤ q` (at most `q`
  outer cells are occupied after `q` queries), and `s` the Born-weighted `freshScore`, the minimum
  over the two branches. An invalid prefix scores zero (line 6382): `freshScore _ _ _ none = 0`.
  The paper's score is unconditional, failed projections included (lines 6383–6385), as the
  left-hand side here is: an unnormalised sum, with no conditioning on any event.

The new statement is therefore the paper's row-form freshness bound for a prefix that, given `Hb`,
is an eq. (4) prefix; the paper proves it, up to the one step it asserts briefly (lines 2390–2394,
the per-query squared norms summing to `(j − 1) b_{j,±}`), which the old docstring flags too.

## `PaperToScoreQ`

Not stated. The old `PaperToScore` concludes `RowScoreBound`, a bound on `rowScore`, which is read
at the state of the rows world where flight 4 is formed. That world (step 4) does not exist yet;
`PaperToScoreQ` is stated with it.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver

open EchoOT.BatchOT Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open scoped BigOperators

namespace Freshness

variable (P : Params)

/-! ### Copied unchanged from `lean/EchoOT/BatchOT/Receiver/Steps.lean` (model-free) -/

/-- The score of row `i` at a classical flight 1: the smaller of the two branch scores at the
keys the sender reconstructs from `T`.

Copied unchanged from `freshScore` in `lean/EchoOT/BatchOT/Receiver/Steps.lean`. -/
noncomputable def freshScore (g : P.RowPub → P.SharedPub → (ZMod 2 → P.Key) → ZMod 2 → ℝ)
    (T : P.Table) (i : P.Row) : Option P.Flight1 → ℝ
  | none => 0
  | some f1 => min (g (T.setup i) T.shared (EchoOT.BatchOT.Sender.key T f1 i) 0)
      (g (T.setup i) T.shared (EchoOT.BatchOT.Sender.key T f1 i) 1)

/-- The loss `L_Q = (4Q - 2)(1 + Q(Q - 1))`, `L_0 = 1`: eq. (4) (`eq:cubic-mr`, section
"Embedding one challenge at two adaptive MR addresses") of `mr19-one-row-qrom.tex`, not of the
paper's batch sections. `sections/ot-batch-security.tex` uses it without the formula, as the
"two-level random-oracle comparison" of its corrupt-receiver paragraph.

Copied unchanged from `paperL` in `lean/EchoOT/BatchOT/Receiver/Steps.lean`. -/
noncomputable def paperL (Q : ℕ) : ℝ :=
  if Q = 0 then 1 else (4 * (Q : ℝ) - 2) * (1 + (Q : ℝ) * ((Q : ℝ) - 1))

/-! ### Costs on the ports of `ro` -/

/-- The cost of a coherent main-table query on the ports of `ro`: `1` for `mainQuery`, `0` for
every other port. -/
def roMainCost : RO.Port P → ℕ
  | .mainQuery => 1
  | _ => 0

/-- The cost of a classical read on the ports of `ro`: `1` for `mainRead` and `bindRead`, `0` for
the coherent ports. A budget of `0` for it says that no path calls a read port. -/
def roReadCost : RO.Port P → ℕ
  | .mainRead _ => 1
  | .bindRead _ => 1
  | _ => 0

theorem freshScore_nonneg {g : P.RowPub → P.SharedPub → (ZMod 2 → P.Key) → ZMod 2 → ℝ}
    (hg : ∀ A DU k h, 0 ≤ g A DU k h) (T : P.Table) (i : P.Row) (f1 : Option P.Flight1) :
    0 ≤ freshScore P g T i f1 := by
  cases f1 with
  | none => exact le_rfl
  | some f1 => exact le_min (hg _ _ _ _) (hg _ _ _ _)

theorem freshScore_le_one {g : P.RowPub → P.SharedPub → (ZMod 2 → P.Key) → ZMod 2 → ℝ}
    (hg : ∀ A DU k h, g A DU k h ≤ 1) (T : P.Table) (i : P.Row) (f1 : Option P.Flight1) :
    freshScore P g T i f1 ≤ 1 := by
  cases f1 with
  | none => exact zero_le_one
  | some f1 => exact (min_le_left _ _).trans (hg _ _ _ _)

/-! ### The Born-weighted score -/

variable {P} [Nonempty P.Table]

/-- The joint law of the output of `Y` and the final state `(T, Hb)` of `ro`:
`(ro P).runState Y ρ`, at the state type `RO.State P` of `ro`. -/
noncomputable def roLaw {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (Y : ProbOracleComp (QPorts WZ (RO.lend P) (RO.reply P)) (Option P.Flight1))
    (ρ : DeviceState (Wires.card WZ) Ref Unit) : PMF (Option P.Flight1 × RO.State P) :=
  (ro P).runState Y ρ

/-- The Born-weighted score of row `i`: the expectation of `freshScore P g T i f1` over the joint
law of the output `f1` of `Y` and the final state `(T, Hb)` of `ro`. -/
noncomputable def expectedFreshScore {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] (Y : ProbOracleComp (QPorts WZ (RO.lend P) (RO.reply P)) (Option P.Flight1))
    (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (g : P.RowPub → P.SharedPub → (ZMod 2 → P.Key) → ZMod 2 → ℝ) (i : P.Row) : ℝ :=
  ∑ x : Option P.Flight1 × RO.State P, (roLaw Y ρ x).toReal * freshScore P g x.2.1 i x.1

/-- **The weights of `runState` sum to `1`**: the Born weights are normalised by the
`DeviceState` itself, so no hypothesis on `ρ` is needed. -/
theorem sum_roLaw_toReal {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (Y : ProbOracleComp (QPorts WZ (RO.lend P) (RO.reply P)) (Option P.Flight1))
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ∑ x : Option P.Flight1 × RO.State P, (roLaw Y ρ x).toReal = 1 := by
  have h := PMF.tsum_coe (roLaw Y ρ)
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top _ x), h, ENNReal.toReal_one]

theorem expectedFreshScore_nonneg {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] (Y : ProbOracleComp (QPorts WZ (RO.lend P) (RO.reply P)) (Option P.Flight1))
    (ρ : DeviceState (Wires.card WZ) Ref Unit)
    {g : P.RowPub → P.SharedPub → (ZMod 2 → P.Key) → ZMod 2 → ℝ}
    (hg : ∀ A DU k h, 0 ≤ g A DU k h) (i : P.Row) :
    0 ≤ expectedFreshScore Y ρ g i :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (freshScore_nonneg P hg _ _ _)

theorem expectedFreshScore_le_one {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] (Y : ProbOracleComp (QPorts WZ (RO.lend P) (RO.reply P)) (Option P.Flight1))
    (ρ : DeviceState (Wires.card WZ) Ref Unit)
    {g : P.RowPub → P.SharedPub → (ZMod 2 → P.Key) → ZMod 2 → ℝ}
    (hg : ∀ A DU k h, g A DU k h ≤ 1) (i : P.Row) :
    expectedFreshScore Y ρ g i ≤ 1 := by
  calc expectedFreshScore Y ρ g i
      ≤ ∑ x : Option P.Flight1 × RO.State P, (roLaw Y ρ x).toReal :=
        Finset.sum_le_sum fun _ _ =>
          mul_le_of_le_one_right ENNReal.toReal_nonneg (freshScore_le_one P hg _ _ _)
    _ = 1 := sum_roLaw_toReal Y ρ

end Freshness

open Freshness

variable (P : Params) [Nonempty P.Table]

/-- **The paper's freshness bound, over cslib objects. This is an ASSUMPTION, not a lemma**
(target T-fresh, to be proved by stream 1).

For every program `Y` on the ports of the plain oracle `ro P` that calls no read port and makes at
most `q` coherent main-table queries on every path, every state `ρ` of its wires, every row `i` and
every score `g ∈ [0, 1]` whose mean over a uniform target key is at most `ε` for every sibling key,
the Born-weighted score of the better branch at the keys reconstructed from the table is at most
`paperL q · (√ε + √(q / |Pad|))²`.

The old `PaperFreshness` (`lean/EchoOT/BatchOT/Receiver/Steps.lean`) over cslib's
`QMachine.runState`; see the module docstring for the map and the check against eq. (4) and line
6449 of `mr19-one-row-qrom.tex`. -/
def PaperFreshnessQ : Prop :=
  ∀ (WZ : Type) [Wires WZ] (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    (Y : ProbOracleComp (QPorts WZ (RO.lend P) (RO.reply P)) (Option P.Flight1)) (q : ℕ),
    OracleComp.IsCostBounded (portCost (roReadCost P)) Y 0 →
    OracleComp.IsCostBounded (portCost (roMainCost P)) Y q →
    ∀ (ρ : DeviceState (Wires.card WZ) Ref Unit) (i : P.Row)
      (g : P.RowPub → P.SharedPub → (ZMod 2 → P.Key) → ZMod 2 → ℝ) (ε : ℝ),
      (∀ A DU k h, 0 ≤ g A DU k h) → (∀ A DU k h, g A DU k h ≤ 1) →
      (∀ A DU (h : ZMod 2) (k : P.Key),
        𝔼 x : P.Key, g A DU (fun a => if a = h then x else k) h ≤ ε) →
      expectedFreshScore Y ρ g i ≤ paperL q * (√ε + √((q : ℝ) / Fintype.card P.Pad)) ^ 2

/-- **The two-point freshness bound, over cslib objects** (stated, not proved): `PaperFreshnessQ`
with the loss `2 (2q + 1)⁴ (ε + 4 q² / |Pad|)` of the old `TwoLevelFreshness`
(`lean/EchoOT/BatchOT/Receiver/Steps.lean`). -/
def TwoLevelFreshnessQ : Prop :=
  ∀ (WZ : Type) [Wires WZ] (Ref : Type) [Fintype Ref] [DecidableEq Ref]
    (Y : ProbOracleComp (QPorts WZ (RO.lend P) (RO.reply P)) (Option P.Flight1)) (q : ℕ),
    OracleComp.IsCostBounded (portCost (roReadCost P)) Y 0 →
    OracleComp.IsCostBounded (portCost (roMainCost P)) Y q →
    ∀ (ρ : DeviceState (Wires.card WZ) Ref Unit) (i : P.Row)
      (g : P.RowPub → P.SharedPub → (ZMod 2 → P.Key) → ZMod 2 → ℝ) (ε : ℝ),
      (∀ A DU k h, 0 ≤ g A DU k h) → (∀ A DU k h, g A DU k h ≤ 1) →
      (∀ A DU (h : ZMod 2) (k : P.Key),
        𝔼 x : P.Key, g A DU (fun a => if a = h then x else k) h ≤ ε) →
      expectedFreshScore Y ρ g i ≤
        2 * (2 * (q : ℝ) + 1) ^ 4 * (ε + 4 * (q : ℝ) ^ 2 / Fintype.card P.Pad)

end EchoOT.BatchOTq.Receiver
