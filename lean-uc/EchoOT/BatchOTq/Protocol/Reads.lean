module

public import EchoOT.BatchOTq.Protocol.Oracle
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import EchoOT.BatchOT.Model.Honest
public import CslibFrontier.Crypto.Protocols.UC.Machine

/-!
# The honest parties' classical reads of the random oracle

The honest parties of `π` hold no table. They read the oracle's main table at single addresses
(`readMain a`, the port `mainRead a`) and the packet hash at single packets (`readBind p`). The
functions of `Model/Honest.lean` take the whole table `T`; `π` evaluates them on a local copy of
`T` that it has read on the addresses the function depends on, and on an arbitrary table `T₀`
elsewhere:

* `readList l T₀` reads the addresses of `l` one by one into a copy of `T₀`;
* `readEval T₀ S₁ S₂ g` reads the addresses of `S₁`, then those of `S₂ T₁`, computed from the copy
  `T₁` read so far, and returns `g` of the final copy. Two rounds suffice for every honest flight:
  the second set depends on the first reads (for example, the sender reads `F_{i,a}` at an address
  that depends on the value of `H_{i,a}`).

A machine answers the reads from tables `T`, `Hb` (`AnswersReads`); `ro` below any outer activation
does (`answersReads_below`). Against such a machine `readEval` returns `g T`, provided `S₂`
depends on `T` only through `S₁` and `g` only through `S₁ ∪ S₂ T` (`runFrom_readEval`).

The read sets of every honest flight are listed here, with the congruence lemmas that say that the
flight depends only on them (`packet_congr`, `tags_congr`, `flight6_congr`, `flight1_congr`,
`onFlight4_congr`, `output_congr`).
-/

@[expose] public section

namespace EchoOT.BatchOTq

open EchoOT.BatchOT Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable (P : Params)

/-- The ports of `ro`, as an activation with wires `V` calls them. -/
abbrev ROPorts (V : Type) := QPorts V (RO.lend P) (RO.reply P)

variable {P} {V : Type}

/-! ### Reads -/

/-- A classical read of the main table at `a`: the port `mainRead a`, lending nothing. -/
def readMain (a : P.Addr) : ProbOracleComp (ROPorts P V) (P.Val a) :=
  ProbOracleComp.query (spec := ROPorts P V)
    (.inr ⟨.mainRead a, (Function.Embedding.ofIsEmpty : Empty ↪ V)⟩)

/-- A classical read of the packet hash at `p`: the port `bindRead p`, lending nothing. -/
def readBind (p : P.Packet) : ProbOracleComp (ROPorts P V) (BitVec P.wb) :=
  ProbOracleComp.query (spec := ROPorts P V)
    (.inr ⟨.bindRead p, (Function.Embedding.ofIsEmpty : Empty ↪ V)⟩)

/-- `T` on the addresses of `l`, `T₀` elsewhere. -/
def overlay (l : List P.Addr) (T T₀ : P.Table) : P.Table := fun a => if a ∈ l then T a else T₀ a

/-- Read the main table at the addresses of `l`, one `mainRead` each, into a copy of `T₀`. -/
def readList : List P.Addr → P.Table → ProbOracleComp (ROPorts P V) P.Table
  | [], T₀ => pure T₀
  | a :: l, T₀ => do
      let v ← readMain a
      readList l (Function.update T₀ a v)

/-- The little-endian integer encoded by the public address wires. -/
noncomputable def readRank (a : P.Addr) : ℕ :=
  (BitString.equivBitVec (code P.Addr a)).toNat

theorem readRank_injective : Function.Injective (readRank (P := P)) := by
  intro a b h
  exact (code P.Addr).injective (BitString.equivBitVec.injective (BitVec.eq_of_toNat_eq h))

/-- The order is determined by the encoded addresses, even when a caller
constructs the set through a noncanonical enumeration. -/
noncomputable def readOrder (S : Finset P.Addr) : List P.Addr :=
  S.toList.mergeSort fun a b => decide (readRank a ≤ readRank b)

theorem readOrder_perm (S : Finset P.Addr) : (readOrder S).Perm S.toList :=
  List.mergeSort_perm _ _

theorem readOrder_length (S : Finset P.Addr) : (readOrder S).length = S.card :=
  (readOrder_perm S).length_eq.trans (Finset.length_toList _)

theorem readOrder_sorted (S : Finset P.Addr) :
    (readOrder S).Pairwise (fun a b => readRank a ≤ readRank b) := by
  have h := List.pairwise_mergeSort (le := fun a b : P.Addr => decide (readRank a ≤ readRank b))
    (fun a b c h g => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) S.toList
  simpa only [readOrder,decide_eq_true_eq] using h

theorem readOrder_unique (S : Finset P.Addr) (l : List P.Addr) (h : l.Perm S.toList)
    (he : l.Pairwise (fun a b => readRank a ≤ readRank b)) : l = readOrder S :=
  List.Perm.eq_of_pairwise (le := fun a b => readRank a ≤ readRank b)
    (fun _ _ _ _ ab ba => readRank_injective (le_antisymm ab ba)) he (readOrder_sorted S)
    (h.trans (readOrder_perm S).symm)

/-- Read the main table on the finite set `S` into a copy of `T₀`. -/
noncomputable def readSet (S : Finset P.Addr) (T₀ : P.Table) :
    ProbOracleComp (ROPorts P V) P.Table :=
  readList (readOrder S) T₀

/-- Read `S₁` into a copy of `T₀`, then `S₂` of that copy, and evaluate `g` on the result. -/
noncomputable def readEval {β : Type} (T₀ : P.Table) (S₁ : Finset P.Addr)
    (S₂ : P.Table → Finset P.Addr) (g : P.Table → β) : ProbOracleComp (ROPorts P V) β := do
  let T₁ ← readSet S₁ T₀
  let T₂ ← readSet (S₂ T₁) T₁
  return g T₂

/-! ### Machines that answer the reads -/

/-- A machine exporting the ports of `ro` answers the reads from the tables `T` and `Hb` at the
state `s`, without changing it. -/
structure AnswersReads {ιI : Type} {I : ιI → Type} (M : Machine I (ROPorts P V)) (T : P.Table)
    (Hb : P.BindTable) (s : M.State) : Prop where
  main : ∀ (a : P.Addr) (e : RO.lend P (.mainRead a) ↪ V),
    (M.handle (.inr ⟨.mainRead a, e⟩)).run s = (pure (T a, s) : ProbOracleComp I (P.Val a × _))
  bind : ∀ (p : P.Packet) (e : RO.lend P (.bindRead p) ↪ V),
    (M.handle (.inr ⟨.bindRead p, e⟩)).run s = (pure (Hb p, s) : ProbOracleComp I (BitVec P.wb × _))

/-- **`ro` answers the reads** from its tables, below every outer activation. -/
theorem answersReads_below [Nonempty P.Table] (OA : Type) {L V' : Type}
    (ρw : (OA ⊕ Empty) ⊕ L ↪ V') (st : RO.State P) :
    AnswersReads ((ro P).below OA ρw) st.1 st.2 st :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

section Run

variable {ιI : Type} {I : ιI → Type} {M : Machine I (ROPorts P V)} {T : P.Table}
  {Hb : P.BindTable} {s : M.State}

theorem runFrom_readMain (h : AnswersReads M T Hb s) (a : P.Addr) :
    M.runFrom (readMain a) s = pure (T a, s) :=
  (Machine.runFrom_query _ _ _).trans (h.main a _)

theorem runFrom_readBind (h : AnswersReads M T Hb s) (p : P.Packet) :
    M.runFrom (readBind p) s = pure (Hb p, s) :=
  (Machine.runFrom_query _ _ _).trans (h.bind p _)

theorem runFrom_readList (h : AnswersReads M T Hb s) (l : List P.Addr) (T₀ : P.Table) :
    M.runFrom (readList l T₀) s = pure (overlay l T T₀, s) := by
  induction l generalizing T₀ with
  | nil =>
    refine (Machine.runFrom_pure _ _ _).trans (congrArg (fun X => pure (X, s)) ?_)
    funext a
    simp [overlay]
  | cons a l ih =>
    simp only [readList, Machine.runFrom_bind, runFrom_readMain h, pure_bind, ih]
    refine congrArg (fun X => pure (X, s)) ?_
    funext b
    by_cases hb : b ∈ l
    · simp [overlay, hb]
    · by_cases hba : b = a
      · subst hba
        simp [overlay, hb]
      · simp [overlay, hb, hba]

/-- **Reading is reading `T`**: the copy agrees with `T` on what was read. -/
theorem runFrom_readSet (h : AnswersReads M T Hb s) (S : Finset P.Addr) (T₀ : P.Table) :
    M.runFrom (readSet S T₀) s = pure (overlay S.toList T T₀, s) := by
  rw [readSet,runFrom_readList h]
  have he : overlay (readOrder S) T T₀ = overlay S.toList T T₀ := by
    funext a
    simp only [overlay, (readOrder_perm S).mem_iff]
  rw [he]

theorem overlay_of_mem {l : List P.Addr} {T T₀ : P.Table} {a : P.Addr} (ha : a ∈ l) :
    overlay l T T₀ a = T a := by
  simp [overlay, ha]

/-- **The two-round read** returns `g T`, if the second set depends on `T` only through the first
and `g` only through both. -/
theorem runFrom_readEval (h : AnswersReads M T Hb s) {β : Type} (T₀ : P.Table)
    (S₁ : Finset P.Addr) (S₂ : P.Table → Finset P.Addr) (g : P.Table → β)
    (hS₂ : ∀ T' : P.Table, (∀ a ∈ S₁, T' a = T a) → S₂ T' = S₂ T)
    (hg : ∀ T' : P.Table, (∀ a ∈ S₁, T' a = T a) → (∀ a ∈ S₂ T, T' a = T a) → g T' = g T) :
    M.runFrom (readEval T₀ S₁ S₂ g) s = pure (g T, s) := by
  have h₁ : ∀ a ∈ S₁, overlay S₁.toList T T₀ a = T a := fun a ha =>
    overlay_of_mem (Finset.mem_toList.mpr ha)
  have hS := hS₂ _ h₁
  simp only [readEval, Machine.runFrom_bind, runFrom_readSet h, pure_bind, Machine.runFrom_pure]
  congr 2
  refine hg _ (fun a ha => ?_) (fun a ha => ?_)
  · by_cases ha' : a ∈ (S₂ (overlay S₁.toList T T₀)).toList
    · exact overlay_of_mem ha'
    · simp only [overlay, ha', ite_false]
      exact h₁ a ha
  · exact overlay_of_mem (Finset.mem_toList.mpr (hS ▸ ha))

end Run

/-! ### The read sets of the honest flights -/

section Sets

/-- The sender's first reads for its packet: the row setups, the shared setup, and `H_{i,a}` at
the receiver's `(tᵢ, d_{i,a})`. -/
def packetReads (f1 : P.Flight1) : Finset P.Addr :=
  (Finset.univ.image fun i : P.Row => (⟨.setupRow, i⟩ : P.Addr)) ∪ {⟨.setupShared, ()⟩} ∪
    Finset.univ.image fun x : P.Row × ZMod 2 =>
      (⟨.addrH, (x.1, x.2, (f1 x.1).1, (f1 x.1).2 x.2)⟩ : P.Addr)

/-- The sender's second reads for its packet: `F_{i,a}` at `z_a = d_{1-a} + H_a(t, d_a)`. -/
def packetReads₂ (f1 : P.Flight1) (T : P.Table) : Finset P.Addr :=
  Finset.univ.image fun x : P.Row × ZMod 2 =>
    (⟨.addrF, (x.1, x.2, (f1 x.1).2 (x.2 + 1) + T.addrH x.1 x.2 (f1 x.1).1 ((f1 x.1).2 x.2))⟩ :
      P.Addr)

/-- The sender's first reads for flight 4: the check and tweak expansions at `ρ`. -/
def tagReads (ρ : P.Seed) : Finset P.Addr := {⟨.checkExp, ρ⟩, ⟨.tweakExp, ρ⟩}

/-- The sender's second reads for flight 4: both bit tags of every check. -/
def tagReads₂ (c : SendCoins P) (ρ : P.Seed) (T : P.Table) : Finset P.Addr :=
  Finset.univ.image fun x : P.Check × ZMod 2 =>
    (⟨.bit, (c.η, ρ, x.1, x.2, lam P.π (Sender.delta T c ρ) x.2 (mix (T.columns ρ x.1) c.r))⟩ :
      P.Addr)

/-- The sender's reads for flight 6: both output hashes of every position. -/
def flight6Reads (c : SendCoins P) (st : P.Flight4 × P.L) (f5 : P.Flight5) : Finset P.Addr :=
  Finset.univ.image fun x : Fin P.n × ZMod 2 =>
    (⟨.out, (c.ζ, x.1, x.2 + f5.2 x.1,
      lam P.π st.2 (x.2 + f5.2 x.1) (mix (P.outRow f5.1 x.1) c.r))⟩ : P.Addr)

/-- The receiver's first reads for flight 1: the row setups and `F_{i,bᵢ}(zᵢ)`. -/
def flight1Reads (c : RecvCoins P) : Finset P.Addr :=
  (Finset.univ.image fun i : P.Row => (⟨.setupRow, i⟩ : P.Addr)) ∪
    Finset.univ.image fun i : P.Row => (⟨.addrF, (i, c.b i, c.z i)⟩ : P.Addr)

/-- The receiver's second reads for flight 1: `H_{i,bᵢ}(tᵢ, dᵢ)`. -/
def flight1Reads₂ (c : RecvCoins P) (T : P.Table) : Finset P.Addr :=
  Finset.univ.image fun i : P.Row =>
    (⟨.addrH, (i, c.b i, Receiver.key T c i - T.addrF i (c.b i) (c.z i), c.d i)⟩ : P.Addr)

/-- The receiver's first reads for its flight-4 checks: the shared setup and the tweak and check
expansions at its seed. -/
def flight4Reads (c : RecvCoins P) : Finset P.Addr :=
  {⟨.setupShared, ()⟩, ⟨.tweakExp, c.ρ⟩, ⟨.checkExp, c.ρ⟩}

/-- The receiver's second reads for its flight-4 checks: one bit tag per check. -/
def flight4Reads₂ (c : RecvCoins P) (f4 : P.Flight4) (T : P.Table) : Finset P.Addr :=
  Finset.univ.image fun j : P.Check =>
    (⟨.bit, (f4.1.1, c.ρ, j, P.π (mix (T.columns c.ρ j) (Receiver.labels T c c.ρ f4.1)),
      mix (T.columns c.ρ j) (Receiver.labels T c c.ρ f4.1))⟩ : P.Addr)

/-- The receiver's reads for its output: one output hash per position. -/
def outputReads (c : RecvCoins P) (σ : P.Choice) (lab : P.Row → P.L) (f6 : P.Flight6) :
    Finset P.Addr :=
  Finset.univ.image fun j : Fin P.n =>
    (⟨.out, (f6.1, j, σ j + (σ j + P.π (mix (P.outRow c.ab j) lab)),
      mix (P.outRow c.ab j) lab)⟩ : P.Addr)

end Sets

/-! ### The honest flights depend only on their reads -/

section Congr

variable {T T' : P.Table}

theorem packetReads₂_congr (f1 : P.Flight1) (h : ∀ a ∈ packetReads f1, T' a = T a) :
    packetReads₂ f1 T' = packetReads₂ f1 T := by
  have hH : ∀ i a, T'.addrH i a (f1 i).1 ((f1 i).2 a) = T.addrH i a (f1 i).1 ((f1 i).2 a) :=
    fun i a => h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, a))))
  simp only [packetReads₂, hH]

/-- **The packet depends only on its reads.** -/
theorem packet_congr (c : SendCoins P) (f1 : P.Flight1) (h₁ : ∀ a ∈ packetReads f1, T' a = T a)
    (h₂ : ∀ a ∈ packetReads₂ f1 T, T' a = T a) :
    Sender.packet T' c f1 = Sender.packet T c f1 := by
  have hsetup : ∀ i, T'.setup i = T.setup i := fun i =>
    h₁ _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  have hshared : T'.shared = T.shared :=
    h₁ _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
  have hH : ∀ i a, T'.addrH i a (f1 i).1 ((f1 i).2 a) = T.addrH i a (f1 i).1 ((f1 i).2 a) :=
    fun i a => h₁ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, a))))
  have hkey : ∀ i, Sender.key T' f1 i = Sender.key T f1 i := fun i => by
    funext a
    have hF : T'.addrF i a ((f1 i).2 (a + 1) + T.addrH i a (f1 i).1 ((f1 i).2 a)) =
        T.addrF i a ((f1 i).2 (a + 1) + T.addrH i a (f1 i).1 ((f1 i).2 a)) :=
      h₂ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, a)))
    simp only [Sender.key, Params.openKey, hH, hF]
  simp only [Sender.packet, hsetup, hshared, hkey]

theorem delta_congr (c : SendCoins P) (ρ : P.Seed) (h : T'.tweakExp ρ = T.tweakExp ρ) :
    Sender.delta T' c ρ = Sender.delta T c ρ := by
  simp only [Sender.delta, Params.Table.gamma, h]

theorem columns_congr (ρ : P.Seed) (h : T'.checkExp ρ = T.checkExp ρ) :
    T'.columns ρ = T.columns ρ := by
  simp only [Params.Table.columns, h]

theorem tagReads₂_congr (c : SendCoins P) (ρ : P.Seed) (h : ∀ a ∈ tagReads ρ, T' a = T a) :
    tagReads₂ c ρ T' = tagReads₂ c ρ T := by
  have hc : T'.checkExp ρ = T.checkExp ρ := h _ (by simp [tagReads])
  have ht : T'.tweakExp ρ = T.tweakExp ρ := h _ (by simp [tagReads])
  simp only [tagReads₂, delta_congr c ρ ht, columns_congr ρ hc]

/-- **The tags and `Δ` depend only on their reads.** -/
theorem tags_congr (c : SendCoins P) (ρ : P.Seed) (h₁ : ∀ a ∈ tagReads ρ, T' a = T a)
    (h₂ : ∀ a ∈ tagReads₂ c ρ T, T' a = T a) :
    (Sender.tags T' c ρ, Sender.delta T' c ρ) = (Sender.tags T c ρ, Sender.delta T c ρ) := by
  have hc : T'.checkExp ρ = T.checkExp ρ := h₁ _ (by simp [tagReads])
  have ht : T'.tweakExp ρ = T.tweakExp ρ := h₁ _ (by simp [tagReads])
  have hbit : ∀ j v, T'.bit c.η ρ j v (lam P.π (Sender.delta T c ρ) v (mix (T.columns ρ j) c.r)) =
      T.bit c.η ρ j v (lam P.π (Sender.delta T c ρ) v (mix (T.columns ρ j) c.r)) :=
    fun j v => h₂ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, v)))
  have htags : Sender.tags T' c ρ = Sender.tags T c ρ := by
    funext j v
    simp only [Sender.tags, delta_congr c ρ ht, columns_congr ρ hc, hbit]
  rw [htags, delta_congr c ρ ht]

/-- **Flight 6 depends only on its reads.** -/
theorem flight6_congr (c : SendCoins P) (msgs : P.Pairs) (st : P.Flight4 × P.L)
    (f5 : P.Flight5) (h : ∀ a ∈ flight6Reads c st f5, T' a = T a) :
    Sender.flight6 T' c msgs (some st) (some f5) = Sender.flight6 T c msgs (some st) (some f5) := by
  have hout : ∀ j v, T'.out c.ζ j (v + f5.2 j) (lam P.π st.2 (v + f5.2 j)
        (mix (P.outRow f5.1 j) c.r)) =
      T.out c.ζ j (v + f5.2 j) (lam P.π st.2 (v + f5.2 j) (mix (P.outRow f5.1 j) c.r)) :=
    fun j v => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, v)))
  simp only [Sender.flight6, hout]

theorem flight1Reads₂_congr (c : RecvCoins P) (h : ∀ a ∈ flight1Reads c, T' a = T a) :
    flight1Reads₂ c T' = flight1Reads₂ c T := by
  have hsetup : ∀ i, T'.setup i = T.setup i := fun i =>
    h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hF : ∀ i, T'.addrF i (c.b i) (c.z i) = T.addrF i (c.b i) (c.z i) := fun i =>
    h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  simp only [flight1Reads₂, Receiver.key, hsetup, hF]

/-- **Flight 1 depends only on its reads.** -/
theorem flight1_congr (c : RecvCoins P) (h₁ : ∀ a ∈ flight1Reads c, T' a = T a)
    (h₂ : ∀ a ∈ flight1Reads₂ c T, T' a = T a) :
    Receiver.flight1 T' c = Receiver.flight1 T c := by
  have hsetup : ∀ i, T'.setup i = T.setup i := fun i =>
    h₁ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hF : ∀ i, T'.addrF i (c.b i) (c.z i) = T.addrF i (c.b i) (c.z i) := fun i =>
    h₁ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hkey : ∀ i, Receiver.key T' c i = Receiver.key T c i := fun i => by
    simp only [Receiver.key, hsetup]
  have hH : ∀ i, T'.addrH i (c.b i) (Receiver.key T c i - T.addrF i (c.b i) (c.z i)) (c.d i) =
      T.addrH i (c.b i) (Receiver.key T c i - T.addrF i (c.b i) (c.z i)) (c.d i) := fun i =>
    h₂ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  funext i
  simp only [Receiver.flight1, Params.hideKey, hkey, hF, hH]

theorem labels_congr (c : RecvCoins P) (ρ : P.Seed) (L : P.Packet)
    (hs : T'.shared = T.shared) (ht : T'.tweakExp ρ = T.tweakExp ρ) :
    Receiver.labels T' c ρ L = Receiver.labels T c ρ L := by
  unfold Receiver.labels Params.Table.gamma
  rw [hs, ht]

theorem flight4Reads₂_congr (c : RecvCoins P) (f4 : P.Flight4)
    (h : ∀ a ∈ flight4Reads c, T' a = T a) :
    flight4Reads₂ c f4 T' = flight4Reads₂ c f4 T := by
  have hs : T'.shared = T.shared := h _ (by simp [flight4Reads])
  have ht : T'.tweakExp c.ρ = T.tweakExp c.ρ := h _ (by simp [flight4Reads])
  have hc : T'.checkExp c.ρ = T.checkExp c.ρ := h _ (by simp [flight4Reads])
  simp only [flight4Reads₂, labels_congr c c.ρ f4.1 hs ht, columns_congr c.ρ hc]

/-- **The flight-4 checks and labels depend only on their reads**, and on the packet hash only
at the packet. -/
theorem onFlight4_congr (c : RecvCoins P) (Hb : P.BindTable) (hd : P.Flight2) (f4 : P.Flight4)
    (h₁ : ∀ a ∈ flight4Reads c, T' a = T a) (h₂ : ∀ a ∈ flight4Reads₂ c f4 T, T' a = T a) :
    Receiver.onFlight4 T' (fun _ => Hb f4.1) c (some hd) (some f4) =
      Receiver.onFlight4 T Hb c (some hd) (some f4) := by
  have hs : T'.shared = T.shared := h₁ _ (by simp [flight4Reads])
  have ht : T'.tweakExp c.ρ = T.tweakExp c.ρ := h₁ _ (by simp [flight4Reads])
  have hc : T'.checkExp c.ρ = T.checkExp c.ρ := h₁ _ (by simp [flight4Reads])
  have hbit : ∀ j, T'.bit f4.1.1 c.ρ j
        (P.π (mix (T.columns c.ρ j) (Receiver.labels T c c.ρ f4.1)))
        (mix (T.columns c.ρ j) (Receiver.labels T c c.ρ f4.1)) =
      T.bit f4.1.1 c.ρ j (P.π (mix (T.columns c.ρ j) (Receiver.labels T c c.ρ f4.1)))
        (mix (T.columns c.ρ j) (Receiver.labels T c c.ρ f4.1)) :=
    fun j => h₂ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hcp : Receiver.checksPass T' c c.ρ f4 = Receiver.checksPass T c c.ρ f4 := by
    unfold Receiver.checksPass
    exact decide_eq_decide.mpr
      (by simp only [labels_congr c c.ρ f4.1 hs ht, columns_congr c.ρ hc, hbit])
  simp only [Receiver.onFlight4, Receiver.accepts, hcp, labels_congr c c.ρ f4.1 hs ht]
  rfl

/-- **The receiver's output depends only on its reads.** -/
theorem output_congr (c : RecvCoins P) (σ : P.Choice) (lab : P.Row → P.L) (f6 : P.Flight6)
    (h : ∀ a ∈ outputReads c σ lab f6, T' a = T a) :
    Receiver.output T' c σ (some lab) (some f6) = Receiver.output T c σ (some lab) (some f6) := by
  have hout : ∀ j, T'.out f6.1 j (σ j + (σ j + P.π (mix (P.outRow c.ab j) lab)))
        (mix (P.outRow c.ab j) lab) =
      T.out f6.1 j (σ j + (σ j + P.π (mix (P.outRow c.ab j) lab))) (mix (P.outRow c.ab j) lab) :=
    fun j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  simp only [Receiver.output, hout]

end Congr

end EchoOT.BatchOTq
