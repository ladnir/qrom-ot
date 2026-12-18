import QromOT.Grouped.Certified.Reduction.Gate.Spike
import QromOT.Grouped.Certified.Sender.DirectAux.Machine

/-! # X4g2: the gate parameter of a programmed cache

The direct machine (X4d) answers a public evaluation with `directReply E base cache`, the answer
of the global state `CacheList.state base cache`. The gate family of X4g1 answers from a local
overlay over the local seeded table and a foreign overlay over the foreign seeded table. At a
cache `cache` of the direct machine the parameter is

* local overlay: the cells of `cache` in session `sid` (`localEntries sid cache`), then the
  boot patch `patch`;
* foreign overlay: the whole cache (`ForeignEntry Sid k` is the cell type of `CacheList`; only
  foreign sessions are read, `answerAt_foreign_congr`).

**`gateReply_cache`**: if the base table is `overlay patch (table (polyHashes k) c)` in session
`sid` and `foreignTable (polyForeign Sid k) c'` in every other session, the family's reply at
`cacheParam k sid c c' patch cache` is `directReply (encoding k) base cache`, for every cache.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Gate
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global
open FS.Seeded FS.Growing Direct

section Local
variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid]

/-- **The local cells of a cache**: its cells in session `sid`, in cache order (newest first). -/
def localEntries (sid : Sid) (cache : CacheList S Sid) : List (Σ x : S.Address, S.Value x) :=
  cache.filterMap fun e => if e.1.1 = sid then some ⟨e.1.2, e.2⟩ else none

theorem dlookup_localEntries (sid : Sid) (cache : CacheList S Sid) (x : S.Address) :
    (localEntries sid cache).dlookup x = cache.dlookup (sid, x) := by
  induction cache with
  | nil => rfl
  | cons e cache ih =>
    obtain ⟨⟨t, y⟩, v⟩ := e
    by_cases ht : t = sid
    · subst ht
      have hl : localEntries t (⟨(t, y), v⟩ :: cache) = ⟨y, v⟩ :: localEntries t cache := by
        simp [localEntries]
      rw [hl]
      by_cases hx : x = y
      · subst hx
        rw [List.dlookup_cons_eq, List.dlookup_cons_eq]
      · rw [List.dlookup_cons_ne _ _ hx, List.dlookup_cons_ne _ _ (fun h => hx (Prod.mk.inj h).2),
          ih]
    · have hl : localEntries sid (⟨(t, y), v⟩ :: cache) = localEntries sid cache := by
        simp [localEntries, ht]
      rw [hl, ih, List.dlookup_cons_ne _ _ (fun h => ht (Prod.mk.inj h).1.symm)]

/-- **The local table of the direct machine is one overlay**: the local cells of the cache,
then the patch, over a local table whose session-`sid` part is the overlay of the patch. -/
theorem directTable_overlay (sid : Sid) (base : Base S Sid) (cache : CacheList S Sid)
    (patch : List (Σ x : S.Address, S.Value x)) (T : S.Table)
    (hloc : ∀ x, base (sid, x) = overlay patch T x) :
    directTable sid base cache = overlay (localEntries sid cache ++ patch) T := by
  funext x
  rw [overlay_append]
  change (cache.dlookup (sid, x)).getD (base (sid, x)) =
    ((localEntries sid cache).dlookup x).getD (overlay patch T x)
  rw [dlookup_localEntries, hloc]

end Local

variable {Sid : Type} [Session Sid] [DecidableEq Sid]

/-- **The gate parameter at a cache**: local overlay the local cells of the cache then the patch,
foreign overlay the whole cache. -/
def cacheParam (k : ℕ) (sid : Sid) {m m' : ℕ} (c : Seed (polyHashes k) m)
    (c' : ForeignSeed (polyForeign Sid k) m') (patch : List (Entry k))
    (cache : CacheList (shape k) Sid) : GateData :=
  gateParam k sid c c' (localEntries sid cache ++ patch) cache

/-- **The family's reply at the parameter of a cache is the direct machine's reply**, when the
base table is the patched local seeded table in session `sid` and the foreign seeded table in
every other session. -/
theorem gateReply_cache (k : ℕ) (sid : Sid) {m m' : ℕ} (c : Seed (polyHashes k) m)
    (c' : ForeignSeed (polyForeign Sid k) m') (patch : List (Entry k))
    (base : Base (shape k) Sid)
    (hloc : ∀ x, base (sid, x) = overlay patch (Seeded.table (polyHashes k) c) x)
    (hfor : ∀ t, t ≠ sid → ∀ x, base (t, x) = foreignTable (polyForeign Sid k) c' (t, x))
    (cache : CacheList (shape k) Sid) :
    gateReply Sid (cacheParam k sid c c' patch cache) =
      directReply (encoding (Sid := Sid) k) base cache := by
  unfold cacheParam
  rw [gateReply_param, directReply, ← global_at (encoding (Sid := Sid) k) sid,
    ← directTable_eq, directTable_overlay sid base cache patch _ hloc]
  refine answerAt_foreign_congr k sid _ fun t ht x => ?_
  change (cache.dlookup (t, x)).getD (foreignTable (polyForeign Sid k) c' (t, x)) =
    (cache.dlookup (t, x)).getD (base (t, x))
  rw [hfor t ht x]

end QromOT.BatchOT.Grouped.Lattice.Certified.Gate
