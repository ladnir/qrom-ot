import QromOT.Grouped.Certified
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

/-- A grouped code that draws no private coins (every protocol read program). -/
def NoSample {P : Params} {S : Shape P} {β : Type} (p : S.Code β) : Prop :=
  QueriesSatisfy (fun q : ℕ ⊕ S.Address => q.isRight = true) p

theorem NoSample.pure {P : Params} {S : Shape P} {β : Type} (v : β) :
    NoSample (Pure.pure v : S.Code β) := QueriesSatisfy.pure _

theorem NoSample.bind {P : Params} {S : Shape P} {β γ : Type} {p : S.Code β} {q : β → S.Code γ}
    (hp : NoSample p) (hq : ∀ y, NoSample (q y)) : NoSample (p >>= q) :=
  QueriesSatisfy.bind hp hq

theorem NoSample.get {P : Params} {S : Shape P} (x : S.Address) : NoSample (Reads.get (S := S) x) :=
  OracleComp.QueriesSatisfy.query (q := Sum.inr x) rfl

theorem NoSample.vector {P : Params} {S : Shape P} {β : Type} :
    ∀ (n : ℕ) (f : Fin n → S.Code β), (∀ j, NoSample (f j)) → NoSample (Reads.vector n f)
  | 0, _, _ => NoSample.pure _
  | n + 1, f, h => (h 0).bind fun _ =>
      (NoSample.vector n (fun j => f j.succ) fun _ => h _).bind fun _ => NoSample.pure _

theorem NoSample.gather {P : Params} {S : Shape P} {β ι : Type} [Fintype ι] (f : ι → S.Code β)
    (h : ∀ x, NoSample (f x)) : NoSample (Reads.gather f) :=
  (NoSample.vector _ _ fun _ => h _).bind fun _ => NoSample.pure _

variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}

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

/-- **The interface between the compiled programs and D0.** The fetcher reads a `gather` of
coin-free codes in the order of the given enumeration. -/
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

/-- The table fetcher of X4o gathers in every order. -/
theorem tableFetch_gathers (Sid : Type) [Global.Session Sid] [Finite Op] {ι : Type} [Fintype ι]
    (e : ι ≃ Fin (Fintype.card ι)) : (tableFetch Sid Op).GathersAt e :=
  Fetcher.gathersAt_table _ (fun a => a.table) (fun _ _ => rfl) e

/-- `GathersAt` is stable under reindexing. -/
theorem Fetcher.GathersAt.comap {F : Fetcher Op i κ} {ι : Type} [Fintype ι]
    {e : ι ≃ Fin (Fintype.card ι)} (h : F.GathersAt e) {β : Type} (j : β ↪ List Bool)
    (f : β → α) (hf : ComputableInPolyTime f j i) : (F.comap j f hf).GathersAt e :=
  fun b _ g hg => h (f b) g hg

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
      (fun a => Reads.gather (p a)) where
  run := (Compiled.vector F code (fun a => Fintype.card (ι a)) hm width p' body).run
  ppt := (Compiled.vector F code (fun a => Fintype.card (ι a)) hm width p' body).ppt
  exact a := by
    rw [(Compiled.vector F code (fun a => Fintype.card (ι a)) hm width p' body).exact a,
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

/-! ## X1g: the canonical enumerations and the order bundle -/

/-- The identity enumeration of `Fin m` (the one `Wire.fields k .checks` already uses). -/
def finEnum (m : ℕ) : Fin m ≃ Fin (Fintype.card (Fin m)) := finCongr (Fintype.card_fin m).symm

/-- The base-two enumeration of the four branches (`digitEquiv`, X1k3/W2b). -/
def digitEnum : Layout.Digit ≃ Fin (Fintype.card Layout.Digit) :=
  digitEquiv.trans (finCongr (by simp [Layout.Digit]))

/-- **The order hypotheses of the compiled programs**: the fetcher gathers over every index type
of `shape k` in the canonical order. `G = Fin (n k)`, `Check = Fin (count k)`, `Fin P.n`,
`I = Fin 2` and `ZMod 2 = Fin 2` are all `finEnum`; `A = Digit` is `digitEnum`. -/
structure Fetcher.Orders (F : Fetcher Op i κ) : Prop where
  fin : ∀ m, F.GathersAt (finEnum m)
  digit : F.GathersAt digitEnum

/-- A1: every classical table fetcher has the orders, without D0. -/
theorem Fetcher.orders_table (F : Fetcher Op i κ) (T : (a : α) → (shape (κ a)).Table)
    (hT : ∀ a x, F.typed a x = Pure.pure (T a x)) : F.Orders :=
  ⟨fun _ => F.gathersAt_table T hT _, F.gathersAt_table T hT _⟩

theorem tableFetch_orders (Sid : Type) [Global.Session Sid] [Finite Op] :
    (tableFetch Sid Op).Orders :=
  Fetcher.orders_table _ (fun a => a.table) (fun _ _ => rfl)

theorem Fetcher.Orders.comap {F : Fetcher Op i κ} (h : F.Orders) {β : Type} (j : β ↪ List Bool)
    (f : β → α) (hf : ComputableInPolyTime f j i) : (F.comap j f hf).Orders :=
  ⟨fun m => (h.fin m).comap j f hf, h.digit.comap j f hf⟩

/-! ## X1p/X1n: the compiled programs, for every fetcher with the orders -/
section Programs
open FourWay.State (receiver sender)
variable (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)

/-- X1p1. -/
def Compiled.start (r : (a : α) → (shape (κ a)).Receiver)
    (hr : ComputableInPolyTime (fun a => word (receiver (κ a)) (r a)) i encBits) :
    Compiled F (fun a => (Wire.first (κ a)).prod (bvCode (batch (κ a)).wb))
      (fun a => Reads.start (r a)) := sorry

/-- X1p2. -/
def Compiled.reply (s : (a : α) → (shape (κ a)).Sender)
    (hs : ComputableInPolyTime (fun a => word (sender (κ a)) (s a)) i encBits)
    (k : (a : α) → (shape (κ a)).First)
    (hk : ComputableInPolyTime (fun a => word (Wire.first (κ a)) (k a)) i encBits) :
    Compiled F (fun a => (Wire.response (κ a)).prod (bitsCode (label (κ a))))
      (fun a => Reads.reply (s a) (k a)) := sorry

/-- X1p3. The output is `Option (Row → L)`. -/
def Compiled.check (r : (a : α) → (shape (κ a)).Receiver)
    (hr : ComputableInPolyTime (fun a => word (receiver (κ a)) (r a)) i encBits)
    (d : (a : α) → BitVec (batch (κ a)).wb)
    (hd : ComputableInPolyTime (fun a => word (bvCode (batch (κ a)).wb) (d a)) i encBits)
    (R : (a : α) → (shape (κ a)).Response)
    (hR : ComputableInPolyTime (fun a => word (Wire.response (κ a)) (R a)) i encBits) :
    Compiled F (fun a => QromOT.BatchOT.Global.CertifiedNetworkCodecs.option ((bitsCode (label (κ a))).pi (rawRows (κ a))))
      (fun a => Reads.check (r a) (d a) (R a)) := sorry

/-- X1p4. -/
def Compiled.payload (s : (a : α) → (shape (κ a)).Sender)
    (hs : ComputableInPolyTime (fun a => word (sender (κ a)) (s a)) i encBits)
    (M : (a : α) → (batch (κ a)).Pairs)
    (hM : ComputableInPolyTime (fun a => word (QromOT.BatchOT.Global.CertifiedNetworkCodecs.pairs
      (batch (κ a)) (Wire.fields (κ a))) (M a)) i encBits)
    (δ : (a : α) → (batch (κ a)).L)
    (hδ : ComputableInPolyTime (fun a => word (bitsCode (label (κ a))) (δ a)) i encBits)
    (u : (a : α) → Correction (batch (κ a)))
    (hu : ComputableInPolyTime (fun a => word (QromOT.BatchOT.Global.CertifiedNetworkCodecs.flight5
      (batch (κ a)) (Wire.fields (κ a))) (u a)) i encBits) :
    Compiled F (fun a => QromOT.BatchOT.Global.CertifiedNetworkCodecs.flight6
        (batch (κ a)) (Wire.fields (κ a)))
      (fun a => Reads.payload (s a) (M a) (δ a) (u a)) := sorry

/-- X1n: one network activation, over the corruption set, the schedule word and the memory word.
Output `(reply, memory)` in the order of `qWordHandleDep`. -/
def Compiled.network (C : α → Finset (Fin 2))
    (hC : ComputableInPolyTime C i (encFinite (Finset (Fin 2))))
    (q : (a : α) → (shape (κ a)).Schedule)
    (hq : ComputableInPolyTime (fun a => word (Wire.schedule (κ a)) (q a)) i encBits)
    (st : (a : α) → (shape (κ a)).Memory)
    (hst : ComputableInPolyTime (fun a => word (memoryCodeX2.code (κ a)) (st a)) i encBits) :
    Compiled F (fun a => (Wire.realReply (κ a)).prod (memoryCodeX2.code (κ a)))
      (fun a => network (C a) (q a) (st a)) := sorry
end Programs

end QromOT.BatchOT.Grouped.Lattice.Certified
#print axioms QromOT.BatchOT.Grouped.Lattice.Certified.tableFetch_orders
#print axioms QromOT.BatchOT.Grouped.Lattice.Certified.Compiled.gather
