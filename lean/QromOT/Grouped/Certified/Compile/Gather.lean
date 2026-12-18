import QromOT.Grouped.Certified.Compile.Vector
import QromOT.Grouped.Certified.Codes.AddressInput

/-! # X1g: the gather combinator of the compiler and the order hypotheses

`Reads.gather f` reads `f x` for every `x : ι` in the order of `Fintype.equivFin ι`, which is
`Trunc.out` and so not computable by a uniform word program. A word program can only follow a
*chosen* enumeration `e : ι ≃ Fin (card ι)`. The bridge is the hypothesis on the fetcher

* `Fetcher.GathersAt F e`: under `F`, a `gather` of coin-free codes (`NoSample`) has the same
  typed law as the `Reads.vector` read in the order of `e`, re-indexed along `e`.

For a classical table fetcher (`typed a x = pure (T a x)`) the order is not observable, and
`Fetcher.gathersAt_table` proves `GathersAt` for **every** `e` (no D0). The coherent fetchers
(`honestFetch`, `simFetch`) obtain it from D0 (package X1g′). The compiled programs (X1p, X1n,
X1s) take it as the argument `hF : F.Orders`, the bundle of the two canonical orders:

* `Fetcher.Orders.fin m : F.GathersAt (finEnum m)` for every `Fin m` index (`G = Fin (n k)`,
  `Check = Fin (count k)`, `Fin P.n`, `I = Fin 2`, `ZMod 2 = Fin 2`);
* `Fetcher.Orders.digit : F.GathersAt digitEnum` for `A = Digit` (base-two order, `digitEquiv`).

Interface (FOUR-WAY-PLAN3.md §2.1, `audit/a3/Gather.lean`, statements unchanged): `NoSample`
(with `pure`, `bind`, `get`, `vector`, `gather`), `Fetcher.interp_table`, `returns_unique`,
`Fetcher.GathersAt`, `Fetcher.gathersAt_table`, `Fetcher.GathersAt.comap`, `Compiled.gather`,
`finEnum`, `digitEnum`, `Fetcher.Orders`, `Fetcher.orders_table`, `Fetcher.Orders.comap`.
Added for X1g: `NoSample.fetch`, `NoSample.map`, `Compiled.gatherOf` (polynomial width bound),
the nested `Compiled.gather₂`, and the usage examples at the end. The table-fetcher instances
`tableFetch_gathers`, `tableFetch_orders` are in `Compile/GatherAux/Table.lean`, so that the
program files do not import the reduction table stack.

## How a program uses `Compiled.gather`

For `hF : F.Orders` and a gather over `Fin (m a)` (resp. `Digit`) pass
`e := fun a => finEnum (m a)` and `hF := fun a => hF.fin (m a)` (resp. `digitEnum`,
`fun _ => hF.digit`). The body is compiled over the index extended by the unary position, for a
total read family `p' a j` that agrees with `p a ((e a).symm j)` on positions `j < card`:

```
Compiled.gather F hm (fun a => finEnum (m a)) (fun a => hF.fin (m a)) code width
  p hp p' hp' body
```

The output code is `((code a).pi (card (ι a))).transfer (Equiv.arrowCongr (e a) (Equiv.refl _))`:
the word is the concatenation of the element words in the order of `e a`. See the two examples
in the `Usage` section at the end (one over `Fin (m a)`, one over `Digit`); for `Fin (m a)` the
unary length program is `by simpa only [Fintype.card_fin] using hm`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open FS.Growing FourWay
open OracleComp (QueriesSatisfy)

/-! ### Coin-free codes -/

/-- A grouped code that draws no private coins (every protocol read program). -/
def NoSample {P : Params} {S : Shape P} {β : Type} (p : S.Code β) : Prop :=
  QueriesSatisfy (fun q : ℕ ⊕ S.Address => q.isRight = true) p

theorem NoSample.pure {P : Params} {S : Shape P} {β : Type} (v : β) :
    NoSample (Pure.pure v : S.Code β) := QueriesSatisfy.pure _

theorem NoSample.bind {P : Params} {S : Shape P} {β γ : Type} {p : S.Code β} {q : β → S.Code γ}
    (hp : NoSample p) (hq : ∀ y, NoSample (q y)) : NoSample (p >>= q) :=
  QueriesSatisfy.bind hp hq

theorem NoSample.map {P : Params} {S : Shape P} {β γ : Type} {p : S.Code β} (g : β → γ)
    (hp : NoSample p) : NoSample (g <$> p) := by
  rw [map_eq_bind_pure_comp]
  exact hp.bind fun _ => NoSample.pure _

theorem NoSample.get {P : Params} {S : Shape P} (x : S.Address) : NoSample (Reads.get (S := S) x) :=
  OracleComp.QueriesSatisfy.query (q := Sum.inr x) rfl

/-- A single typed fetch draws no coins. -/
theorem NoSample.fetch {P : Params} (S : Shape P) (d : Purpose) (x : S.Input d) :
    NoSample (Reads.fetch S d x) :=
  NoSample.get _

theorem NoSample.vector {P : Params} {S : Shape P} {β : Type} :
    ∀ (n : ℕ) (f : Fin n → S.Code β), (∀ j, NoSample (f j)) → NoSample (Reads.vector n f)
  | 0, _, _ => NoSample.pure _
  | n + 1, f, h => (h 0).bind fun _ =>
      (NoSample.vector n (fun j => f j.succ) fun _ => h _).bind fun _ => NoSample.pure _

theorem NoSample.gather {P : Params} {S : Shape P} {β ι : Type} [Fintype ι] (f : ι → S.Code β)
    (h : ∀ x, NoSample (f x)) : NoSample (Reads.gather f) :=
  (NoSample.vector _ _ fun _ => h _).bind fun _ => NoSample.pure _

variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}

/-! ### Table fetchers -/

/-- **Under a classical table fetcher a coin-free code is literally `pure` of its value.** -/
theorem Fetcher.interp_table (F : Fetcher Op i κ) (T : (a : α) → (shape (κ a)).Table)
    (hT : ∀ a x, F.typed a x = Pure.pure (T a x)) (a : α) {β : Type}
    (p : (shape (κ a)).Code β) (hp : NoSample p) :
    ∃ v, F.interp a p = Pure.pure v ∧ Reads.Returns (T a) p v := by
  induction p using ProbOracleComp.induction with
  | pure v => exact ⟨v, rfl, Reads.done _ _⟩
  | sample_bind n cont ih =>
    exfalso
    unfold NoSample at hp
    rw [ProbOracleComp.sample_unifFin] at hp
    have := (QueriesSatisfy.liftBind_iff.mp hp).1
    simp at this
  | query_bind q cont ih =>
    obtain ⟨hq, hk⟩ := QueriesSatisfy.liftBind_iff.mp hp
    obtain ⟨v, hv, hr⟩ := ih (T a q) (hk _)
    refine ⟨v, ?_, (Reads.read (T a) q).bind hr⟩
    change ProbOracleComp.simulate (F.typed a) (ProbOracleComp.query q >>= cont) = _
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, hT, pure_bind]
    exact hv

/-- `Returns` determines the value. -/
theorem returns_unique {P : Params} {S : Shape P} {β : Type} {T : S.Table} {p : S.Code β}
    {u v : β} (hu : Reads.Returns T p u) (hv : Reads.Returns T p v) : u = v := by
  unfold Reads.Returns at hu hv
  have h := congrArg PMF.support (hu.symm.trans hv)
  rw [PMF.support_pure, PMF.support_pure, Set.singleton_eq_singleton_iff] at h
  exact (Prod.mk.inj h).1

/-! ### The order hypothesis -/

/-- **The interface between the compiled programs and D0.** The fetcher reads a `gather` of
coin-free codes in the order of the given enumeration: its typed law is that of the
`Reads.vector` read along `e.symm`, re-indexed along `e`. -/
def Fetcher.GathersAt (F : Fetcher Op i κ) {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι)) :
    Prop :=
  ∀ (a : α) {β : Type} (f : ι → (shape (κ a)).Code β), (∀ x, NoSample (f x)) →
    F.interp a (Reads.gather f) =
      (fun v : Fin (Fintype.card ι) → β => v ∘ e) <$>
        F.interp a (Reads.vector (Fintype.card ι) fun j => f (e.symm j))

/-- **A1 (D0-free): a classical table fetcher gathers in every order.** -/
theorem Fetcher.gathersAt_table (F : Fetcher Op i κ) (T : (a : α) → (shape (κ a)).Table)
    (hT : ∀ a x, F.typed a x = Pure.pure (T a x)) {ι : Type} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) : F.GathersAt e := by
  intro a β f hf
  obtain ⟨u, hu, ru⟩ := F.interp_table T hT a _ (NoSample.gather f hf)
  obtain ⟨w, hw, rw'⟩ := F.interp_table T hT a _
    (NoSample.vector _ (fun j => f (e.symm j)) fun _ => hf _)
  have hval : ∀ x, ∃ v, Reads.Returns (T a) (f x) v := fun x =>
    let ⟨v, _, r⟩ := F.interp_table T hT a _ (hf x); ⟨v, r⟩
  choose val hval using hval
  have h1 := returns_unique ru (Reads.gather_returns (T a) f val hval)
  have h2 := returns_unique rw' (Reads.vector_returns (T a) _ _ (fun j => val (e.symm j))
    fun j => hval _)
  rw [hu, hw, map_pure, h1, h2]
  congr 1
  funext x
  simp

/-- `GathersAt` is stable under reindexing. -/
theorem Fetcher.GathersAt.comap {F : Fetcher Op i κ} {ι : Type} [Fintype ι]
    {e : ι ≃ Fin (Fintype.card ι)} (h : F.GathersAt e) {β : Type} (j : β ↪ List Bool)
    (f : β → α) (hf : ComputableInPolyTime f j i) : (F.comap j f hf).GathersAt e :=
  fun b _ g hg => h (f b) g hg

/-! ### The compiled gather -/

/-- `Compiled.gather` with a polynomial bound on the element width (used for nesting). -/
def Compiled.gatherOf (F : Fetcher Op i κ) {ι : α → Type} [∀ a, Fintype (ι a)]
    (hm : ComputableInPolyTime (fun a => Fintype.card (ι a)) i encUnary)
    (e : ∀ a, ι a ≃ Fin (Fintype.card (ι a))) (hF : ∀ a, F.GathersAt (e a))
    {Y : α → Type} (code : (a : α) → BitCode (Y a))
    (hw : PolyBounded (fun a => (i a).length) (fun a => (code a).width))
    (p : (a : α) → ι a → (shape (κ a)).Code (Y a)) (hp : ∀ a x, NoSample (p a x))
    (p' : (a : α) → ℕ → (shape (κ a)).Code (Y a))
    (hp' : ∀ a (j : Fin (Fintype.card (ι a))), p' a j = p a ((e a).symm j))
    (body : WordStage (Op := Op) (encProd i encUnary) (fun b : α × ℕ => code b.1)
      (fun b => F.interp b.1 (p' b.1 b.2))) :
    Compiled F
      (fun a => ((code a).pi (Fintype.card (ι a))).transfer
        (Equiv.arrowCongr (e a) (Equiv.refl (Y a))))
      (fun a => Reads.gather (p a)) where
  run := (Compiled.vectorOf F code (fun a => Fintype.card (ι a)) hm hw p' body).run
  ppt := (Compiled.vectorOf F code (fun a => Fintype.card (ι a)) hm hw p' body).ppt
  exact a := by
    rw [(Compiled.vectorOf F code (fun a => Fintype.card (ι a)) hm hw p' body).exact a,
      hF a a (p a) (hp a), Functor.map_map]
    have hv : (fun j : Fin (Fintype.card (ι a)) => p' a j) = fun j => p a ((e a).symm j) :=
      funext (hp' a)
    change _ <$> F.interp a (Reads.vector (Fintype.card (ι a)) fun j => p' a j) = _
    rw [hv]
    refine congrArg (· <$> _) (funext fun v => ?_)
    change word _ v = word _ (Equiv.arrowCongr (e a) (Equiv.refl (Y a)) (v ∘ e a))
    congr 1
    funext j
    simp [Equiv.arrowCongr]

/-- **X1g: `gather` compiled** from a body over the index extended by the unary position, for a
fetcher that gathers in the order `e`. The output code is the tuple code transported along `e`;
its word is the concatenation of the element words in the order of `e`. -/
def Compiled.gather (F : Fetcher Op i κ) {ι : α → Type} [∀ a, Fintype (ι a)]
    (hm : ComputableInPolyTime (fun a => Fintype.card (ι a)) i encUnary)
    (e : ∀ a, ι a ≃ Fin (Fintype.card (ι a))) (hF : ∀ a, F.GathersAt (e a))
    {Y : α → Type} (code : (a : α) → BitCode (Y a))
    (width : ComputableInPolyTime (fun a => (code a).width) i encUnary)
    (p : (a : α) → ι a → (shape (κ a)).Code (Y a)) (hp : ∀ a x, NoSample (p a x))
    (p' : (a : α) → ℕ → (shape (κ a)).Code (Y a))
    (hp' : ∀ a (j : Fin (Fintype.card (ι a))), p' a j = p a ((e a).symm j))
    (body : WordStage (Op := Op) (encProd i encUnary) (fun b : α × ℕ => code b.1)
      (fun b => F.interp b.1 (p' b.1 b.2))) :
    Compiled F
      (fun a => ((code a).pi (Fintype.card (ι a))).transfer
        (Equiv.arrowCongr (e a) (Equiv.refl (Y a))))
      (fun a => Reads.gather (p a)) :=
  Compiled.gatherOf F hm e hF code width.polyBounded p hp p' hp' body

/-- **A gather of gathers**, compiled from a body over the index extended by both positions
(outer position first). `p' a j j'` is the total read family; it must agree with
`p a ((e a).symm j) ((e' a).symm j')` on positions in range and be coin-free at every outer
position `j` (the inner loop runs at every index of the body, not only in range). The output
code is the transported tuple of transported tuples. -/
def Compiled.gather₂ (F : Fetcher Op i κ) {ι ι' : α → Type} [∀ a, Fintype (ι a)]
    [∀ a, Fintype (ι' a)]
    (hm : ComputableInPolyTime (fun a => Fintype.card (ι a)) i encUnary)
    (hn : ComputableInPolyTime (fun a => Fintype.card (ι' a)) i encUnary)
    (e : ∀ a, ι a ≃ Fin (Fintype.card (ι a))) (e' : ∀ a, ι' a ≃ Fin (Fintype.card (ι' a)))
    (hF : ∀ a, F.GathersAt (e a)) (hF' : ∀ a, F.GathersAt (e' a))
    {Y : α → Type} (code : (a : α) → BitCode (Y a))
    (width : ComputableInPolyTime (fun a => (code a).width) i encUnary)
    (p : (a : α) → ι a → ι' a → (shape (κ a)).Code (Y a))
    (p' : (a : α) → ℕ → ℕ → (shape (κ a)).Code (Y a))
    (hp : ∀ a (j : ℕ) (j' : Fin (Fintype.card (ι' a))), NoSample (p' a j j'))
    (hp' : ∀ a (j : Fin (Fintype.card (ι a))) (j' : Fin (Fintype.card (ι' a))),
      p' a j j' = p a ((e a).symm j) ((e' a).symm j'))
    (body : WordStage (Op := Op) (encProd (encProd i encUnary) encUnary)
      (fun b : (α × ℕ) × ℕ => code b.1.1) (fun b => F.interp b.1.1 (p' b.1.1 b.1.2 b.2))) :
    Compiled F
      (fun a => ((((code a).pi (Fintype.card (ι' a))).transfer
          (Equiv.arrowCongr (e' a) (Equiv.refl (Y a)))).pi (Fintype.card (ι a))).transfer
        (Equiv.arrowCongr (e a) (Equiv.refl (ι' a → Y a))))
      (fun a => Reads.gather fun x => Reads.gather fun x' => p a x x') :=
  Compiled.gatherOf F hm e hF
    (fun a => ((code a).pi (Fintype.card (ι' a))).transfer
      (Equiv.arrowCongr (e' a) (Equiv.refl (Y a))))
    (hn.polyBounded.mul width.polyBounded)
    (fun a x => Reads.gather fun x' => p a x x')
    (fun a x => NoSample.gather _ fun x' => by
      have h := hp a ((e a) x) ((e' a) x')
      rwa [hp', Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h)
    (fun a j => Reads.gather fun x' => p' a j ((e' a) x'))
    (fun a j => by
      refine congrArg Reads.gather (funext fun x' => ?_)
      rw [hp', Equiv.symm_apply_apply])
    (Compiled.gather (F.comap (encProd i encUnary) Prod.fst (ComputableInPolyTime.fst i encUnary))
      (ι := fun b => ι' b.1) (hn.comp (ComputableInPolyTime.fst i encUnary))
      (fun b => e' b.1)
      (fun b => (hF' b.1).comap (encProd i encUnary) Prod.fst (ComputableInPolyTime.fst i encUnary))
      (fun b => code b.1) (width.comp (ComputableInPolyTime.fst i encUnary))
      (fun b x' => p' b.1 b.2 ((e' b.1) x')) (fun b x' => hp b.1 b.2 _)
      (fun b j' => p' b.1 b.2 j')
      (fun b j' => by simp only [Equiv.apply_symm_apply])
      body)

/-! ### The canonical enumerations and the order bundle -/

/-- The identity enumeration of `Fin m` (the one `Wire.fields k .checks` already uses). -/
def finEnum (m : ℕ) : Fin m ≃ Fin (Fintype.card (Fin m)) := finCongr (Fintype.card_fin m).symm

/-- The base-two enumeration of the four branches (`digitEquiv`, X1k3/W2b). -/
def digitEnum : Layout.Digit ≃ Fin (Fintype.card Layout.Digit) :=
  digitEquiv.trans (finCongr (by simp [Layout.Digit]))

/-- **The order hypotheses of the compiled programs**: the fetcher gathers over every index type
of `shape k` in the canonical order. `G = Fin (n k)`, `Check = Fin (count k)`, `Fin P.n`,
`I = Fin 2` and `ZMod 2 = Fin 2` are all `finEnum`; `A = Digit` is `digitEnum`.

Every compiled program takes `hF : F.Orders` and passes `fun a => hF.fin _` (or
`fun _ => hF.digit`) to `Compiled.gather`. Sources: `Fetcher.orders_table` for a classical table
fetcher (`tableFetch_orders`, X4/X5), D0 for the coherent fetchers (X1g′). -/
structure Fetcher.Orders (F : Fetcher Op i κ) : Prop where
  fin : ∀ m, F.GathersAt (finEnum m)
  digit : F.GathersAt digitEnum

/-- A1: every classical table fetcher has the orders, without D0. -/
theorem Fetcher.orders_table (F : Fetcher Op i κ) (T : (a : α) → (shape (κ a)).Table)
    (hT : ∀ a x, F.typed a x = Pure.pure (T a x)) : F.Orders :=
  ⟨fun _ => F.gathersAt_table T hT _, F.gathersAt_table T hT _⟩

/-- The orders survive reindexing (bodies are compiled over `F.comap`). -/
theorem Fetcher.Orders.comap {F : Fetcher Op i κ} (h : F.Orders) {β : Type} (j : β ↪ List Bool)
    (f : β → α) (hf : ComputableInPolyTime f j i) : (F.comap j f hf).Orders :=
  ⟨fun m => (h.fin m).comap j f hf, h.digit.comap j f hf⟩

/-! ### Usage -/

section Examples
variable (F : Fetcher Op i κ) (hF : F.Orders)

/-- Usage: a gather over `Fin (m a)` of returned bit strings, for any fetcher with the orders.
The enumeration is `finEnum`, the order hypothesis `hF.fin`; the body is a `Compiled` over the
fetcher reindexed along `Prod.fst`. -/
example (n : ℕ) (m : α → ℕ) (hm : ComputableInPolyTime m i encUnary)
    (x : α → ℕ → (Fin n → Bool))
    (hx : ComputableInPolyTime (fun b : α × ℕ => word (BitCode.bits n) (x b.1 b.2))
      (encProd i encUnary) encBits) :
    Compiled F
      (fun a => ((BitCode.bits n).pi (Fintype.card (Fin (m a)))).transfer
        (Equiv.arrowCongr (finEnum (m a)) (Equiv.refl _)))
      (fun a => Reads.gather fun j : Fin (m a) => pure (x a j)) :=
  Compiled.gather F (by simpa only [Fintype.card_fin] using hm) (fun a => finEnum (m a))
    (fun a => hF.fin (m a)) (fun _ => BitCode.bits n) (ComputableInPolyTime.const _)
    (fun a j => pure (x a j)) (fun _ _ => NoSample.pure _) (fun a j => pure (x a j))
    (fun _ _ => rfl)
    (Compiled.pure (F.comap _ Prod.fst (ComputableInPolyTime.fst i encUnary))
      (fun b => x b.1 b.2) hx)

/-- Usage: a gather over the four branches `Digit`, with `digitEnum` and `hF.digit`. -/
example (n : ℕ) (x : α → ℕ → (Fin n → Bool))
    (hx : ComputableInPolyTime (fun b : α × ℕ => word (BitCode.bits n) (x b.1 b.2))
      (encProd i encUnary) encBits) :
    Compiled F
      (fun _ => ((BitCode.bits n).pi (Fintype.card Layout.Digit)).transfer
        (Equiv.arrowCongr digitEnum (Equiv.refl _)))
      (fun a => Reads.gather fun t : Layout.Digit => pure (x a (digitEnum t))) :=
  Compiled.gather F (ComputableInPolyTime.const _) (fun _ => digitEnum) (fun _ => hF.digit)
    (fun _ => BitCode.bits n) (ComputableInPolyTime.const _)
    (fun a t => pure (x a (digitEnum t))) (fun _ _ => NoSample.pure _) (fun a j => pure (x a j))
    (fun _ j => by simp)
    (Compiled.pure (F.comap _ Prod.fst (ComputableInPolyTime.fst i encUnary))
      (fun b => x b.1 b.2) hx)

end Examples

end QromOT.BatchOT.Grouped.Lattice.Certified
