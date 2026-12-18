import QromOT.Grouped.Certified.HonestSlot.BootProofAux.Range

/-! # X5b (valid): which words are tape words

* `inRange_senderCode`: a word is a sender coin word of the tape iff it has the width of
  `senderCode k` and its bit at `baseW k` (the first bit of the label difference) is set.
* **`inRange_tape`**: a word is a tape word iff it has the width of `tapeCode Sid k Q` and its bit
  at `sendOff Sid k Q + baseW k` is set; every other field is a full code.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open FS.Seeded FS.Growing SenderMachine TapeCode
open Wire (Full)

theorem getD_take_drop (l : List Bool) (o n i : ℕ) (h : i < n) :
    ((l.drop o).take n).getD i false = l.getD (o + i) false := by
  simp [List.getD_eq_getElem?_getD, h, List.getElem?_drop]

theorem full_restCode (k : ℕ) : Full (restCode k) :=
  Wire.full_prod (Wire.full_bits _) (Wire.full_prod (Wire.full_pi (Wire.full_bits _) _)
    (Wire.full_prod (Wire.full_pi (Wire.full_pi (Wire.full_bits _) _) _)
      (Wire.full_prod (Wire.full_pi (Wire.full_branches (Wire.full_bits _)) _) (Wire.full_bits _))))

theorem full_base (k : ℕ) : Full ((bitsCode (label k)).pi (rawRows k)) :=
  Wire.full_pi (Wire.full_bits _) _

theorem label_pos (k : ℕ) : 0 < (bitsCode (label k)).width :=
  (Nat.mul_one (label k)).symm ▸ Nat.succ_pos _

theorem inRange_delta' (k : ℕ) (u : List Bool) :
    InRange (subtypeCode (bitsCode (label k)) fun δ => (batch k).π δ = 1) u ↔
      u.length = (bitsCode (label k)).width ∧ u.getD 0 false = true := by
  rw [inRange_delta, show (bitsCode (label k)).width = label k from Nat.mul_one _]

theorem sender_iff (u : List Bool) (b a c : ℕ) (ha : 0 < a) :
    ((u.take b).length = b ∧ (((u.drop b).take a).length = a ∧
      ((u.drop b).take a).getD 0 false = true) ∧ ((u.drop b).drop a).length = c) ↔
    (u.length = b + (a + c) ∧ u.getD b false = true) := by
  simp only [List.drop_drop, List.length_take, List.length_drop]
  rw [getD_take_drop _ _ _ _ ha, Nat.add_zero]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨by omega, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨by omega, ⟨by omega, h3⟩, by omega⟩

/-- **The sender coin words**: the width of `senderCode k` and the first bit of the label
difference set. -/
theorem inRange_senderCode (k : ℕ) (u : List Bool) :
    InRange (senderCode k) u ↔
      u.length = (senderCode k).width ∧ u.getD (baseW k) false = true := by
  rw [senderCode, inRange_transfer, inRange_prod, inRange_prod, inRange_full (full_base k),
    inRange_delta', inRange_full (full_restCode k)]
  exact sender_iff u (baseW k) _ (restCode k).width (label_pos k)

theorem chain_iff (w : List Bool) (a1 a2 a3 a4 a5 a6 a7 a8 b : ℕ) (P : List Bool → Prop)
    (hP : ∀ u, P u ↔ (u.length = a5 ∧ u.getD b false = true)) (hb : b < a5) :
    ((w.take a1).length = a1 ∧ ((w.drop a1).take a2).length = a2 ∧
      (((w.drop a1).drop a2).take a3).length = a3 ∧
      ((((w.drop a1).drop a2).drop a3).take a4).length = a4 ∧
      P (((((w.drop a1).drop a2).drop a3).drop a4).take a5) ∧
      ((((((w.drop a1).drop a2).drop a3).drop a4).drop a5).take a6).length = a6 ∧
      (((((((w.drop a1).drop a2).drop a3).drop a4).drop a5).drop a6).take a7).length = a7 ∧
      (((((((w.drop a1).drop a2).drop a3).drop a4).drop a5).drop a6).drop a7).length = a8) ↔
    (w.length = a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + a8)))))) ∧
      w.getD (a1 + (a2 + (a3 + a4)) + b) false = true) := by
  rw [hP]
  simp only [List.drop_drop, List.length_take, List.length_drop]
  rw [getD_take_drop _ _ _ _ hb]
  have he : a1 + a2 + a3 + a4 + b = a1 + (a2 + (a3 + a4)) + b := by omega
  rw [he]
  constructor
  · rintro ⟨h1, h2, h3, h4, ⟨h5, h5'⟩, h6, h7, h8⟩
    exact ⟨by omega, h5'⟩
  · rintro ⟨h, h'⟩
    exact ⟨by omega, by omega, by omega, by omega, ⟨by omega, h'⟩, by omega, by omega, by omega⟩

variable {Sid : Type} [Global.Session Sid]

theorem baseW_lt (k : ℕ) : baseW k < (senderCode k).width := by
  change baseW k < baseW k + ((bitsCode (label k)).width + (restCode k).width)
  have := label_pos k
  omega

/-- **The tape words**: the width of `tapeCode Sid k Q` and the first bit of the label
difference of the sender coins set. -/
theorem inRange_tape (k Q : ℕ) (tw : List Bool) :
    InRange (tapeCode Sid k Q) tw ↔
      tw.length = (tapeCode Sid k Q).width ∧ tw.getD (sendOff Sid k Q + baseW k) false = true := by
  rw [tapeCode, inRange_transfer, inRange_prod, inRange_prod, inRange_prod, inRange_prod,
    inRange_prod, inRange_prod, inRange_prod, inRange_full (full_seed _ _),
    inRange_full (full_columns k), inRange_full (full_coins k), inRange_full (full_foreignSeed _ _),
    inRange_full (full_receiverCode k), inRange_full (Wire.full_first k),
    inRange_full (full_masks k)]
  exact chain_iff tw (seedCode k (degree k Q)).width (columnsCode k).width (coinsCode k).width
    (foreignSeedCode Sid k (2 * Q)).width (senderCode k).width (receiverCode k).width
    (Wire.first k).width (masksCode k).width (baseW k) _
    (inRange_senderCode k) (baseW_lt k)

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
