import QromOT.Grouped.Certified.Reduction.Gate.RunAux.Clean
import QromOT.Grouped.Certified.Reduction.Gate.RunAux.Param
import QromOT.Grouped.Certified.Sender.Direct

/-! # X4g2: the clean gate machine has the run of the direct machine

The corrupt-sender reduction answers the caller's public evaluations by issuing the gates of the
uniform clean circuit family `G : GateCircuit Sid` (X4g1) on `s` private scratch wires, at the
parameter of its current cache (`cacheParam`, `RunAux/Param.lean`).

* `gatePlan G k sid c c' patch st`: the compiled family at `cacheParam k sid c c' patch st.2`.
* `gateOn G k sid c c' patch base s mem`: the clean machine `cleanOn` (`RunAux/Clean.lean`) of
  `encoding k` with these plans: the handles of the direct machine `directOn`, state
  `Memory × CacheList`, initial state `(mem, [])`.
* **`gate_direct`**: when the base table is `overlay patch (table (polyHashes k) c)` in session
  `sid` and `foreignTable (polyForeign Sid k) c'` elsewhere, and the scratch `s` covers the work of
  the family at every cache of at most `limit` cells, the clean machine has the run of
  `directBare (encoding k) sid {0} base mem` for every caller programming at most `limit` cells.
* `tapePatch`, `gateSender`: the boot patch of a sender tape (`patchEntries`, X4o) and the clean
  machine on a tape (X4t) and challenge.
* **`fixedTest_gate`**: the fixed-tape test (X4t) is the run of `gateSender`
  (`fixedTest_bare`, `gate_direct`).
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

/-- **The plan of the clean gate machine** at a state: the compiled family at the parameter of
the cache. -/
def gatePlan (G : GateCircuit Sid) (k : ℕ) (sid : Sid) {m m' : ℕ} (c : Seed (polyHashes k) m)
    (c' : ForeignSeed (polyForeign Sid k) m') (patch : List (Entry k))
    (st : (shape k).Memory × CacheList (shape k) Sid) :
    Plan (encoding (Sid := Sid) k).address.width (encoding (Sid := Sid) k).width :=
  compile G (cacheParam k sid c c' patch st.2)

/-- **The clean gate machine** of the corrupt-sender reduction: the direct machine of
`encoding k` with every public evaluation answered by the gate family on `s` scratch wires. -/
abbrev gateOn (G : GateCircuit Sid) (k : ℕ) (sid : Sid) {m m' : ℕ} (c : Seed (polyHashes k) m)
    (c' : ForeignSeed (polyForeign Sid k) m') (patch : List (Entry k))
    (base : Base (shape k) Sid) (s : ℕ) (mem : (shape k).Memory) :=
  cleanOn (encoding (Sid := Sid) k) sid {0} s base (gatePlan G k sid c c' patch) mem

/-- The plan at a cache implements the direct machine's reply within `s` scratch wires. -/
theorem gatePlan_impl (G : GateCircuit Sid) (k : ℕ) (sid : Sid) {m m' : ℕ}
    (c : Seed (polyHashes k) m) (c' : ForeignSeed (polyForeign Sid k) m')
    (patch : List (Entry k)) (base : Base (shape k) Sid)
    (hloc : ∀ x, base (sid, x) = overlay patch (Seeded.table (polyHashes k) c) x)
    (hfor : ∀ t, t ≠ sid → ∀ x, base (t, x) = foreignTable (polyForeign Sid k) c' (t, x))
    (st : (shape k).Memory × CacheList (shape k) Sid) {s : ℕ}
    (hs : G.work (cacheParam k sid c c' patch st.2) ≤ s) :
    (gatePlan G k sid c c' patch st).impl
      (directReply (encoding (Sid := Sid) k) base st.2) s := by
  refine ⟨hs, ?_⟩
  rw [← gateReply_cache k sid c c' patch base hloc hfor st.2]
  exact G.correct _

variable {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- **X4g2: the clean gate machine has the run of the direct machine** for every caller within
the write budget `limit`, when the scratch covers the family's work at every cache of at most
`limit` cells. -/
theorem gate_direct (G : GateCircuit Sid) (k : ℕ) (sid : Sid) {m m' : ℕ}
    (c : Seed (polyHashes k) m) (c' : ForeignSeed (polyForeign Sid k) m')
    (patch : List (Entry k)) (base : Base (shape k) Sid)
    (hloc : ∀ x, base (sid, x) = overlay patch (Seeded.table (polyHashes k) c) x)
    (hfor : ∀ t, t ≠ sid → ∀ x, base (t, x) = foreignTable (polyForeign Sid k) c' (t, x))
    {s limit : ℕ}
    (hs : ∀ cache : CacheList (shape k) Sid, cache.length ≤ limit →
      G.work (cacheParam k sid c c' patch cache) ≤ s)
    (mem : (shape k).Memory) {Y : (encoding (Sid := Sid) k).CallerProgram W α}
    (hY : OracleComp.IsCostBounded (portCost writePrice) Y limit) (ρ : Encoding.Device W Ref) :
    (gateOn G k sid c c' patch base s mem).run Y ρ =
      (directBare (encoding (Sid := Sid) k) sid {0} base mem).run Y ρ :=
  clean_run _ sid {0} s limit base _ mem
    (fun st h => gatePlan_impl G k sid c c' patch base hloc hfor st (hs st.2 h)) hY ρ

/-! ### On a sender tape -/

section Tape
variable {k Q : ℕ}

/-- **The boot patch of a sender tape** at a challenge: the patch cells of the first packet
(`patchEntries`, outer bank, inner bank, matrix cells over the lists `lg`, `li`). -/
def tapePatch (lg : List (shape k).G) (li : List (shape k).Index) (t : SenderTape Sid k Q)
    (b : (shape k).A) (A : Finset (shape k).A) (a : (shape k).A)
    (ch : Switch.Challenge (shape k)) : List (Entry k) :=
  patchEntries lg li t.first t.masks ch.1
    (Switch.permute (shape k) t.receiver.choice b
      (Function.update (Switch.columns (S := shape k) ch.1 A t.columns t.coins) a ch.2))

/-- **The clean gate machine on a sender tape** and challenge. -/
abbrev gateSender (G : GateCircuit Sid) (sid : Sid) (lg : List (shape k).G)
    (li : List (shape k).Index) (t : SenderTape Sid k Q) (b : (shape k).A)
    (A : Finset (shape k).A) (a : (shape k).A) (ch : Switch.Challenge (shape k)) (s : ℕ) :=
  gateOn G k sid t.seed t.foreign (tapePatch lg li t b A a ch) (directBase sid t b A a ch) s
    (t.memory b)

/-- **X4g2 on a tape: the fixed-tape test is the run of the clean gate machine**, for every
caller programming at most `limit` cells, when the lists `lg`, `li` cover the matrix rows and
the bank indices and the scratch covers the family's work at every cache of at most `limit`
cells. -/
theorem fixedTest_gate (G : GateCircuit Sid) (sid : Sid) {lg : List (shape k).G}
    {li : List (shape k).Index} (hg : ∀ j, j ∈ lg) (hi : ∀ j, j ∈ li)
    (t : SenderTape Sid k Q) (b : (shape k).A) (A : Finset (shape k).A) (a : (shape k).A)
    (w : List Bool) {s limit : ℕ}
    (hs : ∀ cache : CacheList (shape k) Sid, cache.length ≤ limit →
      G.work (cacheParam k sid t.seed t.foreign (tapePatch lg li t b A a (challengeOf k w))
        cache) ≤ s)
    {Y : (encoding (Sid := Sid) k).CallerProgram W Bool}
    (hY : OracleComp.IsCostBounded (portCost writePrice) Y limit) (ρ : Encoding.Device W Ref) :
    fixedTest (encoding (Sid := Sid) k) sid Y ρ b A a t w =
      (gateSender G sid lg li t b A a (challengeOf k w) s).run Y ρ := by
  rw [fixedTest_bare]
  refine (gate_direct G k sid t.seed t.foreign _ _ (fun x => ?_) (fun j hj x => ?_) hs
    (t.memory b) hY ρ).symm
  · rw [directBase_self, tapePatch, overlay_patch hg hi]
    rfl
  · exact directBase_ne sid t b A a _ hj x

end Tape

end QromOT.BatchOT.Grouped.Lattice.Certified.Gate
