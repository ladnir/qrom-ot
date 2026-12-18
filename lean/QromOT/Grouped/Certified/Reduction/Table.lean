import QromOT.Grouped.Certified.Reduction.TableAux.Bank
import QromOT.Grouped.Flat

/-! # X4o: the classical table view of the reduction machines

The reduction machines of X4/X5 run the honest parties **classically**: the plain real
execution reads `localTable sid g` (`plainReal`, `networkAt`), where `g` starts as
`fresh sid B T'`, `T'` the seeded local table patched by the challenge and the first packet
(`Switch.initial`), and later carries the honest parties' programmed batches.

* `TableView Sid`: the security parameter `k`, the **stored descriptor banks** `loc` (local) and
  `for` (foreign) as plain bank words (tag words; widths, modulus and coefficient words), the
  patch entries and the programmed cache, each a list of typed entries (first match wins).
  As in the binary `Efficiency/Sampling/Lookup.lean`, the modulus and coefficient words are
  ordinary input words, never validated: the typed semantics is defined from the stored words
  (`TableAux/Bank.lean`), total on arbitrary banks.
* `TableView.table a = overlay a.cache (overlay a.patch (bankTable a.k a.loc))`, where
  `bankTable k loc x` decodes `seedWord (loc, fetchWord k x)`; `TableView.base a = bankBase a.k a.for`.
* `TableView.ofSeeds k c c' patch cache`: the view storing the banks of typed seeds;
  `ofSeeds_table`: its table is `overlay cache (overlay patch (Seeded.table (polyHashes k) c))`,
  `ofSeeds_base`: its base is `foreignTable (polyForeign Sid k) c'`; `ofSeeds_inj`.
* **index word** `TableView.enc`: unary `k`, the two stored banks, and the word pairs of patch and
  cache (`entryPair`). Injective (`data_injective`).
* `tableWord`: first-match lookup in the cache, then in the patch, else the seeded cell word of
  the local bank cut or padded to the answer width (`bankWord`); polynomial time
  (`tableWord_ppt`) and exact on fetch words for every view (`tableWord_fetch`).
* **`tableFetch Sid Op : Fetcher Op (TableView.enc Sid) TableView.k`** (X1a) with
  `typed a x = pure (a.table x)` and `run p = pure (tableWord (p.1.data, p.2))`.

## Linking a compiled program to the typed semantics

`Fetcher.interp a p` is `simulate (fun x => pure (T x)) p`, which still contains the private
samples of `p` (the free monad keeps them), so it is not literally `pure v`. What holds is a
statement about every stateful run (the form the machine semantics consumes):

* `Fetcher.runWith_of_table`: for any fetcher whose typed reads are `pure (T a x)` and any
  `hp : Compiled F code p`, running the word program `hp.run a` against **any** stateful
  oracle from `s` is `(runWith Reads.lookup (p a) (T a)).map (fun r => (word (code a) r.1, s))`:
  the typed read program run on the table, its value encoded, the oracle state untouched.
* `Fetcher.runWith_of_returns`: hence `Reads.Returns (T a) (p a) v` gives
  `runWith oracle (hp.run a) s = PMF.pure (word (code a) v, s)`.
* `tableFetch_runWith` (any `comap` of `tableFetch`, the form X4m1 uses with its machine-state
  index) and `tableFetch_network`: a compiled `network C q st` returns the code word of
  `networkAt (f b).table C q st` (`network_returns`).

With `local_program`, `local_fresh` and `overlay_patch` (`TableAux/Overlay.lean`), a machine
that keeps `cache = w_n ++ … ++ w_1` and the boot patch `patchEntries …` has
`a.table = localTable sid g` for the game state `g`, so `networkAt (localTable sid g)` is
returned exactly.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open Turing.MultiTapeTM ComputableInPolyTime
open FS.Growing FourWay Seeded TableWords

/-- **The classical table view**: the stored descriptor banks of both tables (plain words,
modulus words included, never validated), patch entries and programmed cache. The session type
`Sid` indexes the foreign part (`TableView.base`). -/
structure TableView (Sid : Type) [Global.Session Sid] where
  /-- The security parameter. -/
  k : ℕ
  /-- The stored local descriptor bank (tag words; widths, modulus and coefficient words). -/
  loc : Bank
  /-- The stored foreign descriptor bank; read by the coherent gate, never by a party. -/
  «for» : Bank
  /-- The patch entries (boot data), first match wins. -/
  patch : List (Σ x : (shape k).Address, (shape k).Value x)
  /-- The programmed cache, newest batch first. -/
  cache : List (Σ x : (shape k).Address, (shape k).Value x)

variable (Sid : Type) [Global.Session Sid]

namespace TableView
variable {Sid}

/-- **The table the honest parties read**: cache, then patch, over the local bank table. -/
def table (a : TableView Sid) : (shape a.k).Table :=
  overlay a.cache (overlay a.patch (bankTable a.k a.loc))

/-- **The foreign base table** of the view: the foreign bank table (`bankBase`). -/
def base (a : TableView Sid) : Base (shape a.k) Sid := bankBase a.k a.for

/-- The word data of a view. -/
abbrev Data := ℕ × Bank × Bank × Pairs × Pairs

abbrev dataEnc : Data ↪ List Bool :=
  encProd encUnary (encProd bankEnc (encProd bankEnc (encProd pairsEnc pairsEnc)))

/-- **The index word data**: unary `k`, the two stored banks, word pairs of patch and cache. -/
def data (a : TableView Sid) : Data :=
  (a.k, a.loc, a.for, a.patch.map (entryPair a.k), a.cache.map (entryPair a.k))

theorem data_injective : Function.Injective (data (Sid := Sid)) := by
  rintro ⟨k, l, f, P, C⟩ ⟨k₂, l₂, f₂, P₂, C₂⟩ h
  simp only [data, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, hP, hC⟩ := h
  obtain rfl := List.map_injective_iff.mpr (entryPair_injective k) hP
  obtain rfl := List.map_injective_iff.mpr (entryPair_injective k) hC
  rfl

variable (Sid) in
/-- **The index word of a view.** -/
def enc : TableView Sid ↪ List Bool :=
  ⟨fun a => dataEnc a.data, dataEnc.injective.comp data_injective⟩

theorem data_ppt : ComputableInPolyTime (data (Sid := Sid)) (enc Sid) dataEnc :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- The security parameter of a view, in unary. -/
theorem k_ppt : ComputableInPolyTime (TableView.k (Sid := Sid)) (enc Sid) encUnary :=
  data_ppt.fst'

/-! ### The view of typed seeds -/

/-- **The view of typed seeds**: it stores the banks of the seeds (`bankOf`, the modulus words
included), the patch and the cache. -/
def ofSeeds (k : ℕ) {m m' : ℕ} (c : Seed (polyHashes k) m)
    (c' : ForeignSeed (polyForeign Sid k) m')
    (patch cache : List (Σ x : (shape k).Address, (shape k).Value x)) : TableView Sid :=
  ⟨k, bankOf (localQuery k m c), bankOf (foreignQuery Sid k m' c'), patch, cache⟩

section OfSeeds
variable (k : ℕ) {m m' : ℕ} (c : Seed (polyHashes k) m) (c' : ForeignSeed (polyForeign Sid k) m')
  (patch cache : List (Σ x : (shape k).Address, (shape k).Value x))

@[simp] theorem ofSeeds_k : (ofSeeds k c c' patch cache).k = k := rfl

/-- **The table of a view of typed seeds** is the overlay on the seeded table (`seedWord_local`). -/
theorem ofSeeds_table :
    (ofSeeds k c c' patch cache).table =
      overlay cache (overlay patch (Seeded.table (polyHashes k) c)) := by
  change overlay cache (overlay patch (bankTable k (bankOf (localQuery k m c)))) = _
  rw [bankTable_local]

/-- **The foreign base of a view of typed seeds** is the foreign seeded table. -/
theorem ofSeeds_base :
    (ofSeeds k c c' patch cache).base = foreignTable (polyForeign Sid k) c' :=
  bankBase_foreign k m' c'

end OfSeeds

/-- The stored banks determine the typed seeds. -/
theorem ofSeeds_inj {k m₁ m₁' m₂ m₂' : ℕ} {c₁ : Seed (polyHashes k) m₁}
    {c₁' : ForeignSeed (polyForeign Sid k) m₁'} {c₂ : Seed (polyHashes k) m₂}
    {c₂' : ForeignSeed (polyForeign Sid k) m₂'}
    {P₁ C₁ P₂ C₂ : List (Σ x : (shape k).Address, (shape k).Value x)}
    (h : ofSeeds k c₁ c₁' P₁ C₁ = ofSeeds k c₂ c₂' P₂ C₂) :
    m₁ = m₂ ∧ HEq c₁ c₂ ∧ m₁' = m₂' ∧ HEq c₁' c₂' ∧ P₁ = P₂ ∧ C₁ = C₂ := by
  simp only [ofSeeds, TableView.mk.injEq, true_and, heq_eq_eq] at h
  obtain ⟨hl, hf, hP, hC⟩ := h
  obtain ⟨hm, hc⟩ := localBank_inj hl
  obtain ⟨hm', hc'⟩ := foreignBank_inj hf
  exact ⟨hm, hc, hm', hc', hP, hC⟩

end TableView

open TableView

/-! ### The word program -/

/-- **The table read on words**: cache, then patch (first match), else the seeded cell word of
the stored local bank, cut or padded to the answer width (`bankWord`). -/
def tableWord (p : TableView.Data × List Bool) : List Bool :=
  (p.1.2.2.2.2.lookup p.2).getD ((p.1.2.2.2.1.lookup p.2).getD (bankWord ((p.1.1, p.1.2.1), p.2)))

theorem tableWord_ppt :
    ComputableInPolyTime tableWord (encProd TableView.dataEnc encBits) encBits := by
  have hv := fst TableView.dataEnc encBits
  have hw := snd TableView.dataEnc encBits
  have hlocal := hv.snd'.fst'
  have hpatch := hv.snd'.snd'.snd'.fst'
  have hcache := hv.snd'.snd'.snd'.snd'
  have hseed := bankWord_ppt.comp ((hv.fst'.prod hlocal).prod hw)
  exact optionGetDWithInput (listLookup_with hcache hw)
    (optionGetDWithInput (listLookup_with hpatch hw) hseed)

variable {Sid}

/-- **Exactness on fetch words**, for every view (any stored bank, any modulus word). -/
theorem tableWord_fetch (a : TableView Sid) (x : (shape a.k).Address) :
    tableWord (a.data, fetchWord a.k x) = valueWord a.k x (a.table x) := by
  simp only [tableWord, TableView.data, lookup_pairs, bankWord_fetch, Option.getD_map]
  rfl

variable (Sid) in
/-- **The classical table fetcher** (X1a `Fetcher`): typed reads are `pure` of the view's table. -/
def tableFetch (Op : Type) [DecidableEq Op] [Finite Op] :
    Fetcher Op (TableView.enc Sid) (TableView.k (Sid := Sid)) where
  typed a x := pure (a.table x)
  run p := pure (tableWord (p.1.data, p.2))
  ppt := (tableWord_ppt.comp ((data_ppt.comp (fst _ encBits)).prod (snd _ encBits))).isOraclePPTOn
  exact a x := by
    rw [map_pure, tableWord_fetch]

theorem tableFetch_typed (Op : Type) [DecidableEq Op] [Finite Op] (a : TableView Sid)
    (x : (shape a.k).Address) : (tableFetch Sid Op).typed a x = pure (a.table x) := rfl

/-! ### Running compiled programs against a table fetcher -/

/-- Against a stateless table reader, a typed read program keeps the state and runs as on the
table (`Reads.lookup`). -/
theorem runWith_table {k : ℕ} {β : Type} (T : (shape k).Table) (p : (shape k).Code β)
    {State : Type} (s : State) :
    ProbOracleComp.runWith (fun x st => PMF.pure (T x, st)) p s =
      (ProbOracleComp.runWith Reads.lookup p T).map fun r => (r.1, s) := by
  induction p using ProbOracleComp.induction with
  | pure a => simp
  | sample_bind n cont ih =>
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg _ (funext ih)
  | query_bind q cont ih =>
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_query, PMF.pure_bind, Reads.lookup, PMF.pure_bind]
    exact ih _

section Run
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}

/-- **A compiled program over a table fetcher runs as its typed read program on the table**,
against every stateful oracle, leaving the oracle state unchanged. -/
theorem Fetcher.runWith_of_table (F : Fetcher Op i κ) (T : (a : α) → (shape (κ a)).Table)
    (hT : ∀ a x, F.typed a x = pure (T a x)) {Y : α → Type} {code : (a : α) → BitCode (Y a)}
    {p : (a : α) → (shape (κ a)).Code (Y a)} (hp : Compiled F code p) (a : α) {State : Type}
    (oracle : Op × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith oracle (hp.run a) s =
      (ProbOracleComp.runWith Reads.lookup (p a) (T a)).map fun r => (word (code a) r.1, s) := by
  have hh : (fun x => ProbOracleComp.runWith oracle (F.typed a x)) =
      fun x st => PMF.pure (T a x, st) :=
    funext fun x => funext fun st => by rw [hT]; exact ProbOracleComp.runWith_pure _ _ _
  rw [hp.exact a, ProbOracleComp.runWith_map, Fetcher.interp, ProbOracleComp.runWith_simulate, hh,
    runWith_table, PMF.map_comp]
  rfl

/-- **`Returns` link**: a read program returning `v` on the table compiles to a word program
returning the code word of `v`, against every stateful oracle. -/
theorem Fetcher.runWith_of_returns (F : Fetcher Op i κ) (T : (a : α) → (shape (κ a)).Table)
    (hT : ∀ a x, F.typed a x = pure (T a x)) {Y : α → Type} {code : (a : α) → BitCode (Y a)}
    {p : (a : α) → (shape (κ a)).Code (Y a)} (hp : Compiled F code p) (a : α) {v : Y a}
    (h : Reads.Returns (T a) (p a) v) {State : Type}
    (oracle : Op × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith oracle (hp.run a) s = PMF.pure (word (code a) v, s) := by
  unfold Reads.Returns at h
  rw [F.runWith_of_table T hT hp a oracle s, h, PMF.pure_map]

end Run

section TableRun
variable {Op : Type} [DecidableEq Op] [Finite Op] {β : Type} (j : β ↪ List Bool)
  (f : β → TableView Sid) (hf : ComputableInPolyTime f j (TableView.enc Sid))

/-- **The `Returns` link for the table fetcher** over any index `β` projecting to a view. -/
theorem tableFetch_runWith {Y : β → Type} {code : (b : β) → BitCode (Y b)}
    {p : (b : β) → (shape (f b).k).Code (Y b)}
    (hp : Compiled ((tableFetch Sid Op).comap j f hf) code p) (b : β) {v : Y b}
    (h : Reads.Returns (f b).table (p b) v) {State : Type}
    (oracle : Op × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith oracle (hp.run b) s = PMF.pure (word (code b) v, s) :=
  Fetcher.runWith_of_returns _ (fun b => (f b).table) (fun _ _ => rfl) hp b h oracle s

/-- **A compiled network activation returns `networkAt` of the view's table.** -/
theorem tableFetch_network {code : (b : β) → BitCode (shape (f b).k).Step}
    (C : Finset (Fin 2)) (q : (b : β) → (shape (f b).k).Schedule)
    (st : (b : β) → (shape (f b).k).Memory)
    (hp : Compiled ((tableFetch Sid Op).comap j f hf) code fun b => network C (q b) (st b))
    (b : β) {State : Type} (oracle : Op × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith oracle (hp.run b) s =
      PMF.pure (word (code b) (networkAt (f b).table C (q b) (st b)), s) :=
  tableFetch_runWith j f hf hp b (network_returns _ C (q b) (st b)) oracle s

end TableRun

/-! ### The view's table as the game's local table -/

/-- Pushing a programmed batch onto the cache overlays it on the view's table. -/
theorem table_push (a : TableView Sid) (w : List (Σ x : (shape a.k).Address, (shape a.k).Value x)) :
    ({a with cache := w ++ a.cache} : TableView Sid).table = overlay w a.table :=
  overlay_append _ _ _

/-- **The cache invariant is preserved by honest programming.** If the view's table is the
local table of `g`, pushing the batch keeps it the local table of the programmed state. -/
theorem table_program [DecidableEq Sid] (sid : Sid) (a : TableView Sid)
    (g : ProgrammableRO.State Sid (shape a.k).Value) (h : a.table = localTable sid g)
    (w : List (Σ x : (shape a.k).Address, (shape a.k).Value x)) :
    ({a with cache := w ++ a.cache} : TableView Sid).table =
      localTable sid (g.program (.component
        (⟨sid, none⟩ : Cslib.Crypto.Protocols.UC.ProgrammableRO.Position Sid 2)) w).2 := by
  rw [table_push, local_program, h]

/-- **The boot view of the sender test**: empty cache, patch `patchEntries …` over the local
bank table; its table is the local table of the fresh game state. -/
theorem table_boot [DecidableEq Sid] (sid : Sid) (a : TableView Sid) (hc : a.cache = [])
    {lg : List (shape a.k).G} {li : List (shape a.k).Index} (hg : ∀ j, j ∈ lg)
    (hi : ∀ j, j ∈ li) (kf : (shape a.k).First) (z : (shape a.k).Masks)
    (M : (shape a.k).G → (batch a.k).RowPub) (K : (shape a.k).Keys)
    (hp : a.patch = patchEntries lg li kf z M K) (B : Base (shape a.k) Sid) :
    a.table = localTable sid (fresh sid B
      (Shape.program kf z ((shape a.k).matrices.write (bankTable a.k a.loc) M) K)) := by
  rw [local_fresh, TableView.table, hc, overlay_nil, hp, overlay_patch hg hi]

end QromOT.BatchOT.Grouped.Lattice.Certified
