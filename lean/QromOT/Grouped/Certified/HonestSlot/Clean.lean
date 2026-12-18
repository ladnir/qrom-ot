import QromOT.Grouped.Certified.HonestSlot.CleanAux.Run
import QromOT.Grouped.Certified.Reduction.Gate.Run

/-! # X5g: the clean gate machine of the honest slot has the run of the lazy book machine

The honest analogue of X4g2 (`Reduction/Gate/Run.lean`). The both-honest reduction runs W8's
lazy book machine (`honestLazy`, S4): its state is the clock and the lazy cache of the book
(`Clock × Lazy.Cache`, encodable) together with the programmed cache. It answers the caller's
public evaluations by issuing the gates of the uniform clean circuit family `G : GateCircuit Sid`
(X4g1) on `s` private scratch wires, at the parameter of its current cache (`cacheParam`).

* `bookPlan G k sid c c' patch st`: the compiled family at `cacheParam k sid c c' patch st.2`.
* `gateBook G k sid c c' patch s act x`: the clean book machine `cleanBook`
  (`CleanAux/Run.lean`) of `encoding k` with these plans.
* **`book_gate`**: when the base table is `overlay patch (table (polyHashes k) c)` in session
  `sid` and `foreignTable (polyForeign Sid k) c'` elsewhere, and the scratch `s` covers the work of
  the family at every cache of at most `limit` cells, the clean book machine has the run of
  `bookBare (encoding k) act x base` for every caller programming at most `limit` cells.
* `honestPatch`, `honestAct`, `gateHonest`: the boot patch of an honest tape (the sender patch
  `tapePatch` at the honest slot `a₀ = (shape k).bits.symm 0`, no hybrid column), the lazy action
  `val (t.honestTable ch) ∘ Lazy.lazyStep …`, and the clean machine on a tape and challenge.
* **`honest_gate`**: `gateHonest` has the run of `honestLazy` (no allowance hypothesis).
* **`fixedHonest_gate`**: the fixed-tape honest test (X5t) is the run of `gateHonest`
  (`fixedHonest_lazy`, which needs `E.allowed sid ∅ Y`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Gate
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global QromOT.BatchOT.Global.CertifiedGate
open FS.Seeded FS.Growing Direct

variable {Sid : Type} [Session Sid] [DecidableEq Sid]

/-- **The plan of the clean book machine** at a state: the compiled family at the parameter of
the cache. -/
def bookPlan (G : GateCircuit Sid) (k : ℕ) (sid : Sid) {m m' : ℕ} (c : Seed (polyHashes k) m)
    (c' : ForeignSeed (polyForeign Sid k) m') (patch : List (Entry k)) {X : Type}
    (st : X × CacheList (shape k) Sid) :
    Plan (encoding (Sid := Sid) k).address.width (encoding (Sid := Sid) k).width :=
  compile G (cacheParam k sid c c' patch st.2)

/-- **The clean gate book machine**: the book machine of `encoding k` for the classical action
`act` from clock `x`, every public evaluation answered by the gate family on `s` scratch wires. -/
abbrev gateBook (G : GateCircuit Sid) (k : ℕ) (sid : Sid) {m m' : ℕ} (c : Seed (polyHashes k) m)
    (c' : ForeignSeed (polyForeign Sid k) m') (patch : List (Entry k)) (s : ℕ) {X : Type}
    (act : Action (shape k) X) (x : X) :=
  cleanBook (encoding (Sid := Sid) k) s (bookPlan G k sid c c' patch) act x

variable {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- **X5g: the clean gate book machine has the run of the book machine** for every caller within
the write budget `limit`, when the scratch covers the family's work at every cache of at most
`limit` cells. -/
theorem book_gate (G : GateCircuit Sid) (k : ℕ) (sid : Sid) {m m' : ℕ}
    (c : Seed (polyHashes k) m) (c' : ForeignSeed (polyForeign Sid k) m')
    (patch : List (Entry k)) (base : Base (shape k) Sid)
    (hloc : ∀ x, base (sid, x) = overlay patch (Seeded.table (polyHashes k) c) x)
    (hfor : ∀ t, t ≠ sid → ∀ x, base (t, x) = foreignTable (polyForeign Sid k) c' (t, x))
    {s limit : ℕ}
    (hs : ∀ cache : CacheList (shape k) Sid, cache.length ≤ limit →
      G.work (cacheParam k sid c c' patch cache) ≤ s)
    {X : Type} (act : Action (shape k) X) (x : X)
    {Y : (encoding (Sid := Sid) k).CallerProgram W α}
    (hY : OracleComp.IsCostBounded (portCost writePrice) Y limit) (ρ : Encoding.Device W Ref) :
    (gateBook G k sid c c' patch s act x).run Y ρ =
      (bookBare (encoding (Sid := Sid) k) act x base).run Y ρ := by
  refine clean_book_run _ s limit base _ act x (fun st h => ⟨hs st.2 h, ?_⟩) hY ρ
  rw [← gateReply_cache k sid c c' patch base hloc hfor st.2]
  exact G.correct _

/-! ### On an honest tape -/

section Tape
variable {k Q : ℕ}

/-- **The boot patch of an honest tape** at a challenge: the sender patch `tapePatch` at the
honest slot `a₀ = (shape k).bits.symm 0` with no hybrid column. -/
def honestPatch (lg : List (shape k).G) (li : List (shape k).Index) (t : HonestTape Sid k Q)
    (ch : Switch.Challenge (shape k)) : List (Entry k) :=
  tapePatch lg li t ((shape k).bits.symm 0) ∅ ((shape k).bits.symm 0) ch

/-- **The lazy action of an honest tape** at a challenge: W8's `Lazy.lazyStep`, reading the
patched local table `t.honestTable ch`. Its clock is `Clock × Lazy.Cache`. -/
def honestAct (fake : Bool) (t : HonestTape Sid k Q) (ch : Switch.Challenge (shape k)) :
    Action (shape k) (PublicRun.Clock (batch k) × Lazy.Cache (shape k)) :=
  fun i z => val (t.honestTable ch)
    (Lazy.lazyStep t.sender t.first t.receiver.choice t.receiver.matrix fake i z)

/-- **The clean gate machine on an honest tape** and challenge: the lazy action from the start
clock and empty lazy cache, public evaluations by the gate family on `s` scratch wires. -/
abbrev gateHonest (G : GateCircuit Sid) (sid : Sid) (lg : List (shape k).G)
    (li : List (shape k).Index) (fake : Bool) (t : HonestTape Sid k Q)
    (ch : Switch.Challenge (shape k)) (s : ℕ) :=
  gateBook G k sid t.seed t.foreign (honestPatch lg li t ch) s (honestAct fake t ch)
    (.start none none, none, none)

/-- The base table of the honest run is the sender's base table at the honest slot. -/
theorem honestBase_eq (sid : Sid) (t : HonestTape Sid k Q) (ch : Switch.Challenge (shape k)) :
    patchBase sid t.base (t.honestTable ch) =
      directBase sid t ((shape k).bits.symm 0) ∅ ((shape k).bits.symm 0) ch := rfl

/-- **X5g on a tape: the clean gate machine has the run of the lazy book machine**, for every
caller programming at most `limit` cells, when the lists `lg`, `li` cover the matrix rows and the
bank indices and the scratch covers the family's work at every cache of at most `limit` cells. -/
theorem honest_gate (G : GateCircuit Sid) (sid : Sid) {lg : List (shape k).G}
    {li : List (shape k).Index} (hg : ∀ j, j ∈ lg) (hi : ∀ j, j ∈ li) (fake : Bool)
    (t : HonestTape Sid k Q) (ch : Switch.Challenge (shape k)) {s limit : ℕ}
    (hs : ∀ cache : CacheList (shape k) Sid, cache.length ≤ limit →
      G.work (cacheParam k sid t.seed t.foreign (honestPatch lg li t ch) cache) ≤ s)
    {Y : (encoding (Sid := Sid) k).CallerProgram W α}
    (hY : OracleComp.IsCostBounded (portCost writePrice) Y limit) (ρ : Encoding.Device W Ref) :
    (gateHonest G sid lg li fake t ch s).run Y ρ =
      (honestLazy (encoding (Sid := Sid) k) sid fake t ch).run Y ρ := by
  refine (book_gate G k sid t.seed t.foreign _ (patchBase sid t.base (t.honestTable ch))
    (fun x => ?_) (fun j hj x => ?_) hs _ _ hY ρ).trans (book_bare _ _ _ _ Y ρ)
  · rw [honestBase_eq, directBase_self, honestPatch, tapePatch, overlay_patch hg hi]
    rfl
  · rw [honestBase_eq]
    exact directBase_ne sid t _ ∅ _ ch hj x

/-- **X5g: the fixed-tape honest test is the run of the clean gate machine**, for every allowed
caller programming at most `limit` cells, when the lists `lg`, `li` cover the matrix rows and the
bank indices and the scratch covers the family's work at every cache of at most `limit` cells. -/
theorem fixedHonest_gate (G : GateCircuit Sid) (sid : Sid) {lg : List (shape k).G}
    {li : List (shape k).Index} (hg : ∀ j, j ∈ lg) (hi : ∀ j, j ∈ li) (fake : Bool)
    (t : HonestTape Sid k Q) (w : List Bool) {s limit : ℕ}
    (hs : ∀ cache : CacheList (shape k) Sid, cache.length ≤ limit →
      G.work (cacheParam k sid t.seed t.foreign (honestPatch lg li t (challengeOf k w))
        cache) ≤ s)
    {Y : (encoding (Sid := Sid) k).CallerProgram W Bool}
    (ok : (encoding (Sid := Sid) k).allowed sid ∅ Y)
    (hY : OracleComp.IsCostBounded (portCost writePrice) Y limit) (ρ : Encoding.Device W Ref) :
    fixedHonest (encoding (Sid := Sid) k) sid Y ρ fake t w =
      (gateHonest G sid lg li fake t (challengeOf k w) s).run Y ρ :=
  (fixedHonest_lazy _ sid Y ρ ok fake t w).trans (honest_gate G sid hg hi fake t _ hs hY ρ).symm

end Tape

end QromOT.BatchOT.Grouped.Lattice.Certified.Gate
