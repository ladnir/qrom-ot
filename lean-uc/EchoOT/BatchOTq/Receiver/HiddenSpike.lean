module

public import EchoOT.BatchOTq.Oracle.Refresh
public import EchoOT.BatchOT.Model.Honest
public import EchoOT.BatchOTq.Common.Basic

/-!
# Spike: step 6 (Hidden) as one oracle step

The question: can step 6 of the corrupt-receiver chain be **one** `abs_sub_run_withInit_le` step
with nonce `n = Δ`, constant `2` and cost `1` per coherent main query (the merge S3 of the plan),
instead of two segments?

## Part 1: the coupling core

`core fA fB g step init` is a flat closed machine with state `(side, n, s) : Bool × N × S`. The
switch `side` and the nonce `n` are set by `init` and never change; only the common part `s` moves.

* `main` applies the XOR gate of `fA n s` on side A (`side = true`) and of `fB s` on side B;
* `aux` applies the XOR gate of `g s` on both sides (the packet hash);
* `cls i` is a classical step `step i : S → E i × S` on the common part: its reply is the same on
  both sides and for every `n`.

`core_handlerCoupled`: if, for every `s`, the sets `D s n` off which `fA n s` and `fB s` agree are
pairwise disjoint over `n`, then the activations are coupled along `CoreR` ("side A is
`(true, n, s)`, side B is `(false, n, s)`, for one `s`"), with constant `2`, cost `1` per `main`,
and no trigger. The sets may depend on the state: cslib's `HandlerCoupled` takes an arbitrary
relation of state families, and the energy bound is proved per activation, with the sets chosen
there (`sum_norm_sq_xorGate_sub_le` takes any family `D`). **No change to cslib is needed.**
`core_abs_sub_run_le` is the resulting bound `Q · 2 / √|N|`.

## Part 2: the hidden world's gates fit the core

`HView P` is the common part of the hidden worlds, as far as the gates see it: the sender's
labels `r` and output salt `ζ`, the table `T`, the embedded table `W`, the fresh slice `U`, and,
once flight 6 is sent, `post = some (f5, o)`: the flight 5 acted on and the values written to the
unselected output cells.

* `tableA n v`: side A. Before flight 6, `emb n W T` (the old part (i)); after it, the output
  slice of `ζ` is `U` with the unselected cells `cxf f5 n` overwritten by `o` (the old part (iii)).
* `tableB v`: side B. `T`, then `(outSlice ζ).piecewise U T`.
* `cells v n = bitCells n ∪ outCells (cxf f5 n)`: `tableA_eq` says the tables agree off it, and
  `cells_disjoint` that the family is pairwise disjoint over `n`, cross terms included: every cell
  of `cells v n` has a key (`cellKey`) that determines `n`.
* `hidden_handlerCoupled`, `hidden_abs_sub_run_le`: the core with these gates is coupled, for every
  classical step on views; the gap is at most `Q · 2 / √oddCard`.

## Part 3: the replies are free of `Δ`

* `emb_of_ne_bit`: the embedding changes only the bit-tag domain, so every honest read other than
  the tags (packet, columns, tweak, digest, outputs) is the same on `emb n W T` as on `T`.
* `tagsD_emb`: flight 4's tags, computed with difference `n` from `emb n W T`, are the hidden tags
  with opposite tags `W (η, ρ, ·)`: free of `n`.
* `flight6_tableA`: the honest flight 6 with difference `n`, read from `tableA n v` after the
  overwrite `o = oM - mbar f5`, is the hidden flight 6 with unselected ciphertexts `oM`: free of
  `n`.

Content restated from `lean/EchoOT/BatchOT/Receiver/Proofs/Oracle.lean` (`emb`, `bitCells`,
`setOut`, `cxf`, `outCellsH`, `cells_cover`, `cells_same`, `tagsD_emb`, `f6D_eq`), whose file is
bound to the old execution model and is not imported.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.HiddenSpike

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
  Cslib.Probability Finset

/-! ### Part 1: the coupling core -/

/-- The ports of the core machine: the coupled main gate, a gate common to both sides, and
classical steps. -/
inductive CorePort (ι : Type) : Type
  /-- The coherent query whose gate differs between the sides. -/
  | main
  /-- A coherent query with one gate on both sides (the packet hash). -/
  | aux
  /-- A classical step. -/
  | cls (i : ι)

namespace CorePort

variable {ι : Type}

/-- The wires each port lends. -/
abbrev lend (a b a' b' : ℕ) : CorePort ι → Type
  | .main => Fin (a + b)
  | .aux => Fin (a' + b')
  | .cls _ => Empty

/-- The classical reply of each port. -/
abbrev reply (E : ι → Type) : CorePort ι → Type
  | .main => Unit
  | .aux => Unit
  | .cls i => E i

/-- The count: `1` for a main query, `0` otherwise. -/
def cost : CorePort ι → ℕ
  | .main => 1
  | _ => 0

end CorePort

variable {N S ι : Type} {E : ι → Type} {a b a' b' : ℕ}

/-- The function whose gate a state applies at `main`: `fA n s` on side A, `fB s` on side B. -/
def coreFun (fA : N → S → (Fin a → Bool) → Fin b → Bool) (fB : S → (Fin a → Bool) → Fin b → Bool) :
    Bool × N × S → (Fin a → Bool) → Fin b → Bool
  | (true, n, s) => fA n s
  | (false, _, s) => fB s

/-- **The core machine.** State `(side, n, s)`; `main` applies `coreFun fA fB`, `aux` applies
`g s`, `cls i` runs `step i` on `s`. Both sides are this machine; `init` sets the switch. -/
noncomputable def core (fA : N → S → (Fin a → Bool) → Fin b → Bool)
    (fB : S → (Fin a → Bool) → Fin b → Bool) (g : S → (Fin a' → Bool) → Fin b' → Bool)
    (step : (i : ι) → S → E i × S) (init : ProbComp (Bool × N × S)) :
    QFunctionality (fun _ : Empty => Empty) OracleSpec.empty (CorePort.lend a b a' b')
      (CorePort.reply E) where
  State := Bool × N × S
  init := init
  handle
    | .main => fun s => do
        let _ ← ProbOracleComp.query (spec := ClosedPorts (Empty ⊕ Fin (a + b)))
          (.inl ⟨a + b, Function.Embedding.inr, .unitary (xorGate (coreFun fA fB s))⟩)
        return ((), s)
    | .aux => fun s => do
        let _ ← ProbOracleComp.query (spec := ClosedPorts (Empty ⊕ Fin (a' + b')))
          (.inl ⟨a' + b', Function.Embedding.inr, .unitary (xorGate (g s.2.2))⟩)
        return ((), s)
    | .cls i => fun s => pure ((step i s.2.2).1, (s.1, s.2.1, (step i s.2.2).2))

/-- The relation of the coupling: one common part `s`; side A is `(true, n, s)`, side B is
`(false, n, s)`, for every nonce `n`. There is no triggered state. -/
def CoreR (sA sB : N → Bool × N × S) : Prop :=
  ∃ s, ∀ n, sA n = (true, n, s) ∧ sB n = (false, n, s)

/-- **The core is coupled**, with constant `2`, cost `1` per main query and no trigger, as soon as
the main functions of the two sides differ, for each common part `s`, only on sets `D s n` that are
pairwise disjoint over `n`. The sets may depend on `s`. -/
theorem core_handlerCoupled [Fintype N] (fA : N → S → (Fin a → Bool) → Fin b → Bool)
    (fB : S → (Fin a → Bool) → Fin b → Bool) (g : S → (Fin a' → Bool) → Fin b' → Bool)
    (step : (i : ι) → S → E i × S) (init : ProbComp (Bool × N × S))
    (D : S → N → Set (Fin a → Bool)) (hD : ∀ s, Pairwise (Function.onFun Disjoint (D s)))
    (hf : ∀ s n, ∀ x ∉ D s n, fA n s x = fB s x) :
    (core fA fB g step init).HandlerCoupled 2 CoreR (CorePort.cost (ι := ι)) := by
  rintro q sA sB ⟨s, h⟩
  obtain rfl : sA = fun n => (true, n, s) := funext fun n => (h n).1
  obtain rfl : sB = fun n => (false, n, s) := funext fun n => (h n).2
  have hR : CoreR (fun n => ((true, n, s) : Bool × N × S)) (fun n => (false, n, s)) :=
    ⟨s, fun _ => ⟨rfl, rfl⟩⟩
  cases q with
  | main =>
    exact .query (q := 0) Function.Embedding.inr (fun n => xorGate (fA n s)) (xorGate (fB s))
      (fun n _ => pure ((), (true, n, s))) (fun n _ => pure ((), (false, n, s)))
      (sum_norm_sq_xorGate_sub_le (fB s) (fun n => fA n s) (D s) (hD s)
        (fun n x hx => hf s n x hx))
      (.ret _ _ (Or.inl ⟨⟨(), fun _ => ⟨rfl, rfl⟩⟩, hR⟩))
  | aux =>
    exact .same Function.Embedding.inr (xorGate (g s))
      (fun n _ => pure ((), (true, n, s))) (fun n _ => pure ((), (false, n, s)))
      (.ret _ _ (Or.inl ⟨⟨(), fun _ => ⟨rfl, rfl⟩⟩, hR⟩))
  | cls i =>
    exact .ret _ _ (Or.inl ⟨⟨(step i s).1, fun _ => ⟨rfl, rfl⟩⟩,
      ⟨(step i s).2, fun _ => ⟨rfl, rfl⟩⟩⟩)

/-- **The bound of the core**: two inits that draw `x ∼ μ`, a uniform nonce `n`, and start in
`(true, n, view x)`, respectively `(false, n, view x)`, put probabilities within `Q · 2 / √|N|` on
every event, for every program `Z` with at most `Q` main queries. -/
theorem core_abs_sub_run_le [Fintype N] [Nonempty N]
    (fA : N → S → (Fin a → Bool) → Fin b → Bool) (fB : S → (Fin a → Bool) → Fin b → Bool)
    (g : S → (Fin a' → Bool) → Fin b' → Bool) (step : (i : ι) → S → E i × S)
    (D : S → N → Set (Fin a → Bool)) (hD : ∀ s, Pairwise (Function.onFun Disjoint (D s)))
    (hf : ∀ s n, ∀ x ∉ D s n, fA n s x = fB s x)
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Z : ProbOracleComp (QPorts WZ (CorePort.lend a b a' b') (CorePort.reply E)) α) {Q : ℕ}
    (hZ : OracleComp.IsCostBounded (portCost (CorePort.cost (ι := ι))) Z Q)
    {Ξ : Type} (μ : PMF Ξ) (view : Ξ → S) (initA initB : ProbComp (Bool × N × S))
    (hA : initA.eval = μ.bind fun x => (PMF.uniformOfFintype N).map fun n => (true, n, view x))
    (hB : initB.eval = μ.bind fun x => (PMF.uniformOfFintype N).map fun n => (false, n, view x))
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (Ev : Set α) :
    |(((core fA fB g step initA).run Z ρ).toOuterMeasure Ev).toReal -
      (((core fA fB g step initB).run Z ρ).toOuterMeasure Ev).toReal| ≤
        Q * 2 / √(Fintype.card N) :=
  QMachine.abs_sub_run_withInit_le (M := core fA fB g step initA)
    (core_handlerCoupled fA fB g step initA D hD hf) zero_le_two Z hZ μ
    (fun x n => (true, n, view x)) (fun x n => (false, n, view x))
    (fun x => ⟨view x, fun _ => ⟨rfl, rfl⟩⟩) initA initB hA hB ρ Ev

/-! ### Part 2: the hidden world's tables -/

section Hidden

variable {P : Params}

variable (P) in
/-- The odd labels, the range of `Δ`. -/
abbrev OddL : Type := {Δ : P.L // P.π Δ = 1}

variable (P) in
/-- The table embedded at the opposite tag cells. -/
abbrev WTab : Type := P.Salt × P.Seed × P.Check → ZMod 2

/-- The mixed label `xⱼ = aⱼᵀ r` at seed `ρ`. -/
def xj (r : P.Row → P.L) (T : P.Table) (ρ : P.Seed) (j : P.Check) : P.L := mix (T.columns ρ j) r

/-- The mixed label `(B r)ⱼ` of a flight 5. -/
def yj (r : P.Row → P.L) (f5 : P.Flight5) (j : Fin P.n) : P.L := mix (P.outRow f5.1 j) r

/-- Whether an address is a `Δ`-shifted opposite tag cell `(η', ρ', j, π xⱼ(ρ') + 1, xⱼ(ρ') + Δ)`,
for any salt `η'` and seed `ρ'`. -/
def bitCellB (r : P.Row → P.L) (T : P.Table) (Δ : P.L) : P.Addr → Bool
  | ⟨.bit, (_, ρ', j, v, x)⟩ => decide (v = P.π (xj r T ρ' j) + 1 ∧ x = xj r T ρ' j + Δ)
  | _ => false

/-- The `Δ`-shifted opposite tag cells. -/
def bitCells (r : P.Row → P.L) (T : P.Table) (Δ : P.L) : Finset P.Addr :=
  univ.filter fun a => bitCellB r T Δ a = true

/-- **The embedding** (old part (i)): write `W (η', ρ', j)` into the `Δ`-shifted opposite tag cell
of `(η', ρ', j)`. -/
def emb (r : P.Row → P.L) (Δ : P.L) (W : WTab P) (T : P.Table) : P.Table
  | ⟨.bit, (η', ρ', j, v, x)⟩ =>
    if v = P.π (xj r T ρ' j) + 1 ∧ x = xj r T ρ' j + Δ then W (η', ρ', j)
    else T ⟨.bit, (η', ρ', j, v, x)⟩
  | a => T a

/-- Overwrite the output cells `(ζ, j, cx j)` by `o j`. -/
def setOut (ζ : P.OutSalt) (cx : Fin P.n → ZMod 2 × P.L) (o : Fin P.n → P.M) (U : P.Table) :
    P.Table
  | ⟨.out, (ζ', j, v, x)⟩ =>
    if ζ' = ζ ∧ v = (cx j).1 ∧ x = (cx j).2 then o j else U ⟨.out, (ζ', j, v, x)⟩
  | a => U a

/-- Whether an address is one of the output cells `(ζ, j, cx j)`. -/
def outCellB (ζ : P.OutSalt) (cx : Fin P.n → ZMod 2 × P.L) : P.Addr → Bool
  | ⟨.out, (ζ', j, v, x)⟩ => decide (ζ' = ζ ∧ v = (cx j).1 ∧ x = (cx j).2)
  | _ => false

/-- The output cells `(ζ, j, cx j)`. -/
def outCells (ζ : P.OutSalt) (cx : Fin P.n → ZMod 2 × P.L) : Finset P.Addr :=
  univ.filter fun a => outCellB ζ cx a = true

/-- The unselected output cells of flight 5 `f5` with difference `Δ`:
`(π (B r)ⱼ + 1, (B r)ⱼ + Δ)`. -/
def cxf (r : P.Row → P.L) (f5 : P.Flight5) (Δ : P.L) : Fin P.n → ZMod 2 × P.L :=
  fun j => (P.π (yj r f5 j) + 1, yj r f5 j + Δ)

/-- The unselected messages of flight 5 `f5`. -/
def mbar (r : P.Row → P.L) (msgs : P.Pairs) (f5 : P.Flight5) : Fin P.n → P.M :=
  fun j => msgs j (P.π (yj r f5 j) + f5.2 j + 1)

/-- **The common part of the hidden worlds**, as far as the gates see it. `post` is `none` before
flight 6, and `some (f5, o)` after it: the flight 5 the sender acted on and the values written to
the unselected output cells. -/
structure HView (P : Params) where
  /-- The sender's raw labels. -/
  r : P.Row → P.L
  /-- The output salt. -/
  ζ : P.OutSalt
  /-- The main table. -/
  T : P.Table
  /-- The table embedded at the opposite tag cells. -/
  W : WTab P
  /-- The fresh output slice, from the salt step. -/
  U : P.Table
  /-- After flight 6: the flight 5 and the overwrite of the unselected output cells. -/
  post : Option (P.Flight5 × (Fin P.n → P.M))

/-- **Side A's table** at nonce `n`: the embedded table; after flight 6, its output slice of `ζ`
is `U` with the unselected cells of `(f5, n)` overwritten by `o`. -/
def tableA (n : OddL P) (v : HView P) : P.Table :=
  match v.post with
  | none => emb v.r n.1 v.W v.T
  | some (f5, o) => (outSlice P v.ζ).piecewise (setOut v.ζ (cxf v.r f5 n.1) o v.U)
      (emb v.r n.1 v.W v.T)

/-- **Side B's table**: `T`; after flight 6, its output slice of `ζ` is `U`. -/
def tableB (v : HView P) : P.Table :=
  match v.post with
  | none => v.T
  | some _ => (outSlice P v.ζ).piecewise v.U v.T

/-- The cells where the two sides' tables may differ, at nonce `n`. -/
def cells (v : HView P) (n : OddL P) : Set P.Addr :=
  ↑(bitCells v.r v.T n.1) ∪
    match v.post with
    | none => ∅
    | some (f5, _) => ↑(outCells v.ζ (cxf v.r f5 n.1))

/-- The key of a cell: the shift of its label coordinate from the base label that the view fixes.
A bit cell `(η', ρ', j, v, x)` has key `x - xⱼ(ρ')`; after flight 6 an output cell `(ζ', j, v, x)`
has key `x - (B r)ⱼ`. It does not depend on the nonce. -/
def cellKey (v : HView P) : P.Addr → Option P.L
  | ⟨.bit, (_, ρ', j, _, x)⟩ => some (x - xj v.r v.T ρ' j)
  | ⟨.out, (_, j, _, x)⟩ =>
    match v.post with
    | none => none
    | some (f5, _) => some (x - yj v.r f5 j)
  | _ => none

/-- Off its cells, the embedding leaves the table unchanged. -/
theorem emb_of_not_mem (r : P.Row → P.L) (Δ : P.L) (W : WTab P) (T : P.Table) (a : P.Addr)
    (ha : a ∉ bitCells r T Δ) : emb r Δ W T a = T a := by
  rcases a with ⟨d, x⟩
  cases d with
  | bit =>
    rcases x with ⟨η', ρ', j, v, x⟩
    have hc : ¬ (v = P.π (xj r T ρ' j) + 1 ∧ x = xj r T ρ' j + Δ) := fun hc =>
      ha (Finset.mem_filter.mpr ⟨mem_univ _, decide_eq_true hc⟩)
    simp only [emb, hc, ↓reduceIte]
  | _ => rfl

/-- **The embedding changes only the bit-tag domain.** -/
theorem emb_of_ne_bit (r : P.Row → P.L) (Δ : P.L) (W : WTab P) (T : P.Table) (a : P.Addr)
    (ha : a.1 ≠ .bit) : emb r Δ W T a = T a := by
  rcases a with ⟨d, x⟩
  cases d <;> first | rfl | exact absurd rfl ha

theorem setOut_not_mem (ζ : P.OutSalt) (cx : Fin P.n → ZMod 2 × P.L) (o : Fin P.n → P.M)
    (U : P.Table) (a : P.Addr) (ha : a ∉ outCells ζ cx) : setOut ζ cx o U a = U a := by
  rcases a with ⟨d, x⟩
  cases d with
  | out =>
    rcases x with ⟨ζ', j, v, x⟩
    have hc : ¬ (ζ' = ζ ∧ v = (cx j).1 ∧ x = (cx j).2) := fun hc =>
      ha (Finset.mem_filter.mpr ⟨mem_univ _, decide_eq_true hc⟩)
    simp only [setOut, hc, ↓reduceIte]
  | _ => rfl

/-- At one of its cells, `setOut` writes the new value. -/
theorem setOut_out_cell (ζ : P.OutSalt) (cx : Fin P.n → ZMod 2 × P.L) (o : Fin P.n → P.M)
    (U : P.Table) (j : Fin P.n) (v : ZMod 2) (x : P.L) (hv : v = (cx j).1) (hx : x = (cx j).2) :
    setOut ζ cx o U ⟨.out, (ζ, j, v, x)⟩ = o j := by
  have hc : ζ = ζ ∧ v = (cx j).1 ∧ x = (cx j).2 := ⟨rfl, hv, hx⟩
  simp only [setOut, hc, and_self, ↓reduceIte]

/-- Off the first coordinate of a cell, `setOut` keeps the old value. -/
theorem setOut_out_ne (ζ : P.OutSalt) (cx : Fin P.n → ZMod 2 × P.L) (o : Fin P.n → P.M)
    (U : P.Table) (j : Fin P.n) (v : ZMod 2) (x : P.L) (hv : v ≠ (cx j).1) :
    setOut ζ cx o U ⟨.out, (ζ, j, v, x)⟩ = U ⟨.out, (ζ, j, v, x)⟩ := by
  simp only [setOut, hv, false_and, and_false, ↓reduceIte]

/-- **The tables of the two sides agree off the cells of `n`.** -/
theorem tableA_eq (v : HView P) (n : OddL P) (a : P.Addr) (ha : a ∉ cells v n) :
    tableA n v a = tableB v a := by
  obtain ⟨r, ζ, T, W, U, post⟩ := v
  simp only [cells, Set.mem_union, not_or] at ha
  obtain ⟨hb, ho⟩ := ha
  rcases post with _ | ⟨f5, o⟩
  · exact emb_of_not_mem r n.1 W T a hb
  · simp only [tableA, tableB]
    by_cases hs : a ∈ outSlice P ζ
    · rw [Finset.piecewise_eq_of_mem _ _ _ hs, Finset.piecewise_eq_of_mem _ _ _ hs]
      exact setOut_not_mem ζ _ o U a ho
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hs, Finset.piecewise_eq_of_notMem _ _ _ hs]
      exact emb_of_not_mem r n.1 W T a hb

/-- Every cell of `n` has key `n`. -/
theorem cellKey_of_mem (v : HView P) (n : OddL P) (a : P.Addr) (ha : a ∈ cells v n) :
    cellKey v a = some n.1 := by
  obtain ⟨r, ζ, T, W, U, post⟩ := v
  simp only [cells, Set.mem_union] at ha
  rcases ha with hb | ho
  · have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    rcases a with ⟨d, x⟩
    cases d with
    | bit =>
      rcases x with ⟨η', ρ', j, w, x⟩
      simp only [bitCellB, decide_eq_true_eq] at hb'
      simp only [cellKey, hb'.2, add_sub_cancel_left]
    | _ => simp [bitCellB] at hb'
  · rcases post with _ | ⟨f5, o⟩
    · simp at ho
    · have ho' := (Finset.mem_filter.mp (Finset.mem_coe.mp ho)).2
      rcases a with ⟨d, x⟩
      cases d with
      | out =>
        rcases x with ⟨ζ', j, w, x⟩
        simp only [outCellB, cxf] at ho'
        simp only [cellKey, (of_decide_eq_true ho').2.2, add_sub_cancel_left]
      | _ => simp [outCellB] at ho'

/-- **The cells are pairwise disjoint over the nonce**, bit cells and output cells together. -/
theorem cells_disjoint (v : HView P) : Pairwise (Function.onFun Disjoint (cells v)) := by
  intro n n' hn
  refine Set.disjoint_left.mpr fun a ha ha' => hn (Subtype.ext ?_)
  exact Option.some_injective _ ((cellKey_of_mem v n a ha).symm.trans (cellKey_of_mem v n' a ha'))

/-- The codes of the cells are pairwise disjoint over the nonce. -/
theorem code_cells_disjoint (v : HView P) :
    Pairwise (Function.onFun Disjoint fun n : OddL P => code P.Addr '' cells v n) :=
  fun _ _ h => (Set.disjoint_image_iff (code P.Addr).injective).mpr (cells_disjoint v h)

/-- **The hidden step's gates fit the core**: with side A's main function `mainFun (tableA n v)`
and side B's `mainFun (tableB v)`, the core is coupled with constant `2`, cost `1` per main query
and no trigger, for every classical step on views and every gate `g` common to both sides. -/
theorem hidden_handlerCoupled {X : Type} (g : HView P × X → (Fin a' → Bool) → Fin b' → Bool)
    (step : (i : ι) → HView P × X → E i × (HView P × X))
    (init : ProbComp (Bool × OddL P × (HView P × X))) :
    (core (fun n s => mainFun P (tableA n s.1)) (fun s => mainFun P (tableB s.1)) g step
      init).HandlerCoupled 2 CoreR (CorePort.cost (ι := ι)) :=
  core_handlerCoupled _ _ g step init (fun s n => code P.Addr '' cells s.1 n)
    (fun s => code_cells_disjoint s.1)
    fun s n x hx => mainFun_eq_of_not_mem (fun a ha => tableA_eq s.1 n a ha) x hx

/-- **The hidden step as one oracle step**: `Q · 2 / √oddCard`. -/
theorem hidden_abs_sub_run_le [Nonempty (OddL P)] {X : Type}
    (g : HView P × X → (Fin a' → Bool) → Fin b' → Bool)
    (step : (i : ι) → HView P × X → E i × (HView P × X))
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Z : ProbOracleComp (QPorts WZ (CorePort.lend (bits P.Addr) P.w a' b') (CorePort.reply E)) α)
    {Q : ℕ} (hZ : OracleComp.IsCostBounded (portCost (CorePort.cost (ι := ι))) Z Q)
    {Ξ : Type} (μ : PMF Ξ) (view : Ξ → HView P × X)
    (initA initB : ProbComp (Bool × OddL P × (HView P × X)))
    (hA : initA.eval = μ.bind fun x =>
      (PMF.uniformOfFintype (OddL P)).map fun n => (true, n, view x))
    (hB : initB.eval = μ.bind fun x =>
      (PMF.uniformOfFintype (OddL P)).map fun n => (false, n, view x))
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (Ev : Set α) :
    |(((core (fun n s => mainFun P (tableA n s.1)) (fun s => mainFun P (tableB s.1)) g step
        initA).run Z ρ).toOuterMeasure Ev).toReal -
      (((core (fun n s => mainFun P (tableA n s.1)) (fun s => mainFun P (tableB s.1)) g step
        initB).run Z ρ).toOuterMeasure Ev).toReal| ≤ Q * 2 / √(Fintype.card (OddL P)) :=
  core_abs_sub_run_le _ _ g step (fun s n => code P.Addr '' cells s.1 n)
    (fun s => code_cells_disjoint s.1)
    (fun s n x hx => mainFun_eq_of_not_mem (fun a ha => tableA_eq s.1 n a ha) x hx) Z hZ μ view
    initA initB hA hB ρ Ev

end Hidden

/-! ### Part 3: the replies are free of `Δ` -/

section Replies

variable {P : Params}

theorem lam_self (Δ x : P.L) : lam P.π Δ (P.π x) x = x := by
  simp only [lam, zmod2_add_self, zero_smul, add_zero]

theorem lam_succ (Δ x : P.L) : lam P.π Δ (P.π x + 1) x = x + Δ := by
  have h : P.π x + 1 + P.π x = 1 := by rw [add_right_comm, zmod2_add_self, zero_add]
  simp only [lam, h, one_smul]

/-- The tags with difference `Δ`, at salt `η` and seed `ρ`. -/
def tagsD (r : P.Row → P.L) (η : P.Salt) (T : P.Table) (Δ : P.L) (ρ : P.Seed) :
    P.Check → ZMod 2 → ZMod 2 :=
  fun j v => T.bit η ρ j v (lam P.π Δ v (xj r T ρ j))

/-- The hidden tags: the computed tag at the known slot, `o j` at the other. -/
def tagsO (r : P.Row → P.L) (η : P.Salt) (T : P.Table) (o : P.Check → ZMod 2) (ρ : P.Seed) :
    P.Check → ZMod 2 → ZMod 2 :=
  fun j v => if v = P.π (xj r T ρ j) then T.bit η ρ j v (xj r T ρ j) else o j

theorem xj_emb (r : P.Row → P.L) (Δ : P.L) (W : WTab P) (T : P.Table) (ρ : P.Seed)
    (j : P.Check) : xj r (emb r Δ W T) ρ j = xj r T ρ j := rfl

/-- **Flight 4 is free of `Δ`** (old part (i)): the tags with difference `n`, read from the
embedded table, are the hidden tags with opposite tags `W (η, ρ, ·)`. -/
theorem tagsD_emb (r : P.Row → P.L) (η : P.Salt) (n : OddL P) (W : WTab P) (T : P.Table)
    (ρ : P.Seed) : tagsD r η (emb r n.1 W T) n.1 ρ = tagsO r η T (fun j => W (η, ρ, j)) ρ := by
  funext j v
  simp only [tagsD, tagsO, xj_emb]
  rcases zmod2_eq_or v (P.π (xj r T ρ j)) with rfl | rfl
  · have hne : ¬ (P.π (xj r T ρ j) = P.π (xj r T ρ j) + 1 ∧ xj r T ρ j = xj r T ρ j + n.1) :=
      fun h => zmod2_succ_ne _ h.1.symm
    simp only [lam_self]
    simp only [Params.Table.bit, emb, hne, ↓reduceIte]
  · simp only [lam_succ]
    simp only [Params.Table.bit, emb, and_self, ↓reduceIte, zmod2_succ_ne]

/-- The hidden flight 6: the selected message masked at `(B r)ⱼ`, `oM j` elsewhere. -/
def hiddenF6 (r : P.Row → P.L) (ζ : P.OutSalt) (U : P.Table) (msgs : P.Pairs) (f5 : P.Flight5)
    (oM : Fin P.n → P.M) : Fin P.n → ZMod 2 → P.M :=
  fun j h => if h = P.π (yj r f5 j) + f5.2 j then
      msgs j h + U.out ζ j (P.π (yj r f5 j)) (yj r f5 j)
    else oM j

/-- **Flight 6 is free of `Δ`** (old part (iii)): the honest flight 6 with difference `n`, read
from side A's table after the overwrite `o = oM - mbar f5`, is the hidden flight 6 with unselected
ciphertexts `oM`, which does not depend on `n`. -/
theorem flight6_tableA (n : OddL P) (v : HView P) (c : SendCoins P) (hr : c.r = v.r)
    (hζ : c.ζ = v.ζ) (msgs : P.Pairs) (f5 : P.Flight5) (oM : Fin P.n → P.M)
    (hpost : v.post = some (f5, fun j => oM j - mbar v.r msgs f5 j)) (x4 : P.Flight4) :
    Sender.flight6 (tableA n v) c msgs (some (x4, n.1)) (some f5) =
      some (v.ζ, hiddenF6 v.r v.ζ v.U msgs f5 oM) := by
  obtain ⟨r, ζ, T, W, U, post⟩ := v
  obtain ⟨cr, cΔ, cη, cD₀, cD₁, cenc, cζ⟩ := c
  simp only at hr hζ hpost
  subst hr hζ hpost
  simp only [Sender.flight6, tableA, Option.some.injEq, Prod.mk.injEq, true_and]
  funext j h
  have hmem : ∀ w x, (⟨.out, (cζ, j, w, x)⟩ : P.Addr) ∈ outSlice P cζ := fun _ _ =>
    Finset.mem_filter.mpr ⟨mem_univ _, rfl⟩
  simp only [Params.Table.out, Finset.piecewise_eq_of_mem _ _ _ (hmem _ _)]
  change msgs j h + setOut cζ (cxf cr f5 n.1) (fun j => oM j - mbar cr msgs f5 j) U
    ⟨.out, (cζ, j, h + f5.2 j, lam P.π n.1 (h + f5.2 j) (yj cr f5 j))⟩ =
      hiddenF6 cr cζ U msgs f5 oM j h
  rcases zmod2_eq_or h (P.π (yj cr f5 j) + f5.2 j) with rfl | rfl
  · have e : P.π (yj cr f5 j) + f5.2 j + f5.2 j = P.π (yj cr f5 j) := by
      rw [add_assoc, zmod2_add_self, add_zero]
    rw [e, lam_self, setOut_out_ne cζ _ _ U j _ _ fun hv => zmod2_succ_ne _ hv.symm]
    simp only [hiddenF6]
    rfl
  · have e : P.π (yj cr f5 j) + f5.2 j + 1 + f5.2 j = P.π (yj cr f5 j) + 1 := by
      rw [add_right_comm, add_assoc (P.π _), zmod2_add_self, add_zero]
    rw [e, lam_succ, setOut_out_cell cζ (cxf cr f5 n.1) _ U j (P.π (yj cr f5 j) + 1)
      (yj cr f5 j + n.1) rfl rfl]
    simp only [hiddenF6, zmod2_succ_ne, ↓reduceIte, mbar]
    exact add_sub_cancel _ _

end Replies

end EchoOT.BatchOTq.Receiver.HiddenSpike

