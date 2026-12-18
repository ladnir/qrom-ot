import QromOT.Grouped.Certified.Reduction.Gate.Budget
import QromOT.Grouped.Certified.HonestSlot.Clean

/-! # X5g: one polynomial scratch for both clean gate machines

The clean gate machines of the sender slot (`fixedTest_gate`, X4g2) and of the honest slot
(`fixedHonest_gate`, X5g) take a scratch hypothesis

  `hs : ∀ cache, cache.length ≤ limit → G.work (cacheParam k sid t.seed t.foreign patch cache) ≤ s`.

At a cache of at most `limit` cells the gate parameter `cacheParam` has a local overlay of at most
`limit + patch.length` entries (`localEntries` is a filter of the cache) and a foreign overlay of
at most `limit` entries; the seeds of a tape have `degree k Q` (local) and `2 * Q` (foreign)
coefficients for both slots (`HonestTape = SenderTape`, `honest_poly_shape`). The boot patch over
duplicate-free lists covering the matrix rows (`k + 1`) and the bank indices (`4 (k + 1)`) has at
most `patchCap k = 9 (k + 1)` entries. So by `gateParam_work` and `senderBudget_poly`:

* **`sender_scratch`**, **`honest_scratch`**: for a polynomial evaluation budget `Q` and a
  polynomial write budget `limit`, one polynomial `p` such that `s := p.eval k` discharges `hs`
  of `fixedTest_gate` resp. `fixedHonest_gate` at every `k`, session, tape, slot and challenge.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Gate
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global QromOT.BatchOT.Global.CertifiedGate
open FS.Seeded FS.Growing Direct

/-! ### Lengths of the overlays -/

section Lengths
variable {P : Params} {S : Shape P}

theorem localEntries_length {Sid : Type} [DecidableEq Sid] (sid : Sid) (cache : CacheList S Sid) :
    (localEntries sid cache).length ≤ cache.length :=
  List.length_filterMap_le _ _

theorem patchEntries_length (lg : List S.G) (li : List S.Index) (k : S.First) (z : S.Masks)
    (M : S.G → P.RowPub) (K : S.Keys) :
    (patchEntries lg li k z M K).length = li.length + li.length + lg.length := by
  simp [patchEntries, sliceEntries, Nat.add_assoc]

end Lengths

theorem card_G (k : ℕ) : Fintype.card (shape k).G = k + 1 := by
  have h : Fintype.card (shape k).G = Fintype.card (Fin (k + 1)) :=
    Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_fin]

theorem card_Index (k : ℕ) : Fintype.card (shape k).Index = (k + 1) * 4 := by
  have h : Fintype.card (shape k).Index = Fintype.card (Fin (k + 1) × (Fin 2 → ZMod 2)) :=
    Fintype.card_congr (Equiv.refl _)
  rw [h]
  simp

/-- **The cap of the boot patch**: `k + 1` matrix cells and twice `4 (k + 1)` bank cells. -/
def patchCap (k : ℕ) : ℕ := 9 * (k + 1)

theorem patchCap_poly : PolynomiallyBounded patchCap := by
  unfold patchCap
  fun_prop

variable {Sid : Type} [Session Sid] [DecidableEq Sid]

omit [DecidableEq Sid] in
theorem tapePatch_length {k Q : ℕ} (lg : List (shape k).G) (li : List (shape k).Index)
    (t : SenderTape Sid k Q) (b : (shape k).A) (A : Finset (shape k).A) (a : (shape k).A)
    (ch : Switch.Challenge (shape k)) :
    (tapePatch lg li t b A a ch).length = li.length + li.length + lg.length :=
  patchEntries_length _ _ _ _ _ _

omit [DecidableEq Sid] in
/-- **The boot patch over duplicate-free lists has at most `patchCap k` entries.** -/
theorem tapePatch_cap {k Q : ℕ} {lg : List (shape k).G} {li : List (shape k).Index}
    (hg : lg.Nodup) (hi : li.Nodup) (t : SenderTape Sid k Q) (b : (shape k).A)
    (A : Finset (shape k).A) (a : (shape k).A) (ch : Switch.Challenge (shape k)) :
    (tapePatch lg li t b A a ch).length ≤ patchCap k := by
  rw [tapePatch_length]
  have h1 := hg.length_le_card
  have h2 := hi.length_le_card
  rw [card_G] at h1
  rw [card_Index] at h2
  unfold patchCap
  omega

/-! ### The scratch at a cache -/

/-- **The scratch hypothesis at one cache**: a patch of at most `np` entries and a cache of at
most `limit` cells need the scratch of the cap with overlays `limit + np` and `limit`. -/
theorem cacheParam_work {G : GateCircuit Sid} (budget : CircuitBudget G) (k : ℕ) (sid : Sid)
    {m m' : ℕ} (c : Seed (polyHashes k) m) (c' : ForeignSeed (polyForeign Sid k) m')
    (patch : List (Entry k)) (cache : CacheList (shape k) Sid) {np limit s : ℕ}
    (hp : patch.length ≤ np) (hc : cache.length ≤ limit)
    (hs : budget.work.eval (gateCap Sid k m m' (limit + np) limit) ≤ s) :
    G.work (cacheParam k sid c c' patch cache) ≤ s := by
  refine gateParam_work budget k sid c c' _ cache ?_ hc hs
  rw [List.length_append]
  have := localEntries_length sid cache
  omega

omit [DecidableEq Sid] in
variable (Sid) in
/-- **One polynomial bounds the scratch of the cap** of a tape with evaluation budget `Q` and
write budget `limit`. -/
theorem scratch_poly {G : GateCircuit Sid} (budget : CircuitBudget G) {Q limit : ℕ → ℕ}
    (hQ : PolynomiallyBounded Q) (hlimit : PolynomiallyBounded limit) :
    ∃ p : Polynomial ℕ, ∀ k,
      budget.work.eval (gateCap Sid k (degree k (Q k)) (2 * Q k) (limit k + patchCap k)
        (limit k)) ≤ p.eval k := by
  obtain ⟨p, hp⟩ := senderBudget_poly Sid budget hQ (hlimit.add patchCap_poly) hlimit
  exact ⟨p, fun k => (hp k).1⟩

/-! ### The two slots -/

/-- **X5g: the scratch of the sender slot.** For a polynomial evaluation budget `Q` and write
budget `limit`, one polynomial `p` such that `s := p.eval k` discharges the scratch hypothesis
`hs` of `fixedTest_gate` (at the challenge `challengeOf k w`) for every duplicate-free lists
`lg`, `li`, tape, slots and challenge. -/
theorem sender_scratch {G : GateCircuit Sid} (budget : CircuitBudget G) {Q limit : ℕ → ℕ}
    (hQ : PolynomiallyBounded Q) (hlimit : PolynomiallyBounded limit) :
    ∃ p : Polynomial ℕ, ∀ (k : ℕ) (sid : Sid) {lg : List (shape k).G}
      {li : List (shape k).Index}, lg.Nodup → li.Nodup →
      ∀ (t : SenderTape Sid k (Q k)) (b : (shape k).A) (A : Finset (shape k).A)
        (a : (shape k).A) (ch : Switch.Challenge (shape k)) (cache : CacheList (shape k) Sid),
        cache.length ≤ limit k →
          G.work (cacheParam k sid t.seed t.foreign (tapePatch lg li t b A a ch) cache) ≤
            p.eval k := by
  obtain ⟨p, hp⟩ := scratch_poly Sid budget hQ hlimit
  exact ⟨p, fun k sid lg li hg hi t b A a ch cache hc =>
    cacheParam_work budget k sid _ _ _ cache (tapePatch_cap hg hi t b A a ch) hc (hp k)⟩

/-- **X5g: the scratch of the honest slot.** For a polynomial evaluation budget `Q` and write
budget `limit`, one polynomial `p` such that `s := p.eval k` discharges the scratch hypothesis
`hs` of `fixedHonest_gate` (at the challenge `challengeOf k w`) for every duplicate-free lists
`lg`, `li`, honest tape and challenge. -/
theorem honest_scratch {G : GateCircuit Sid} (budget : CircuitBudget G) {Q limit : ℕ → ℕ}
    (hQ : PolynomiallyBounded Q) (hlimit : PolynomiallyBounded limit) :
    ∃ p : Polynomial ℕ, ∀ (k : ℕ) (sid : Sid) {lg : List (shape k).G}
      {li : List (shape k).Index}, lg.Nodup → li.Nodup →
      ∀ (t : HonestTape Sid k (Q k)) (ch : Switch.Challenge (shape k))
        (cache : CacheList (shape k) Sid), cache.length ≤ limit k →
          G.work (cacheParam k sid t.seed t.foreign (honestPatch lg li t ch) cache) ≤
            p.eval k := by
  obtain ⟨p, hp⟩ := sender_scratch budget hQ hlimit
  exact ⟨p, fun k sid lg li hg hi t ch cache hc => hp k sid hg hi t _ ∅ _ ch cache hc⟩

end QromOT.BatchOT.Grouped.Lattice.Certified.Gate
