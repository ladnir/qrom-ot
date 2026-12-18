import QromOT.Grouped.Certified.Sender.BootProofAux.Split

/-! # X4b′ (validity): which words decode at the sender tape code

`tapeOK Sid k Q w`: the word has the tape width and the first bit of the sender's odd label is
set. **`tapeOK_iff`**: this is exactly `readSome (tapeCode Sid k Q) w ≠ none` (every other
field code is full; the odd label `δ` is a subtype of the labels with `δ 0 = 1`).
`readSome_tape`: a decoded word is the word of its tape. `tapeOK_ppt`: polynomial time.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderBoot
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Lattice.FourWay
open QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod length_word)
open SenderMachine (readSome readSome_word)
open Wire (Full full_prod full_pi full_bits full_branches full_grid)
open FS.Growing

/-! ### Decoding -/

theorem readSome_some {X : Type} (c : BitCode X) {w : List Bool} {x : X}
    (h : readSome c w = some x) : word c x = w := by
  unfold readSome at h
  split_ifs at h with hw
  · have he := c.enc_dec _ _ h
    change List.ofFn (c.enc x) = w
    rw [he]
    apply List.ext_getElem (by simp [hw])
    intro i _ _
    simp

theorem exists_word_of_full {X : Type} (c : BitCode X) (hc : Full c) (v : List Bool)
    (hv : v.length = c.width) : ∃ x, word c x = v := by
  obtain ⟨x, hx⟩ := hc (fun i => v[i.val]'(by omega))
  refine ⟨x, ?_⟩
  change List.ofFn (c.enc x) = v
  rw [hx]
  apply List.ext_getElem (by simp [hv])
  intro i _ _
  simp

/-! ### The sender coins -/

/-- The code of the last five fields of the sender coins. -/
abbrev sndRest (k : ℕ) :=
  (bitsCode (2 * k)).prod (((bitsCode 0).pi 2).prod ((((bitsCode (ecSize k)).pi 2).pi (n k)).prod
    (((Wire.branches (bitsCode (label k))).pi (n k)).prod (bitsCode (n k)))))

theorem full_sndRest (k : ℕ) : Full (sndRest k) :=
  full_prod (full_bits _) (full_prod (full_pi (full_bits _) _) (full_prod
    (full_pi (full_pi (full_bits _) _) _) (full_prod (full_pi (full_branches (full_bits _)) _)
      (full_bits _))))

/-- The odd label as a subtype code. -/
abbrev oddCode (k : ℕ) := TapeCode.subtypeCode (bitsCode (label k)) fun δ => (batch k).π δ = 1

/-- The fields after the base labels and the odd label. -/
def sndRestOf {k : ℕ} (s : (shape k).Sender) :=
  (s.salt, s.offsets, s.coins, s.randomness, s.finalSalt)

theorem word_sender (k : ℕ) (s : (shape k).Sender) :
    word (TapeCode.senderCode k) s = word ((bitsCode (label k)).pi (rawRows k)) s.base ++
      (word (bitsCode (label k)) s.difference.1 ++ word (sndRest k) (sndRestOf s)) := by
  rw [TapeCode.senderCode, Wire.word_transfer, word_prod, word_prod]
  rfl

theorem word_odd_head (k : ℕ) (δ : {δ : (batch k).L // (batch k).π δ = 1}) :
    word (bitsCode (label k)) δ.1 = true :: word (Sample.diffCode k) δ :=
  Sample.word_diff k δ

theorem sender_bit (k : ℕ) (s : (shape k).Sender) :
    (word (TapeCode.senderCode k) s).getD (wBase k) false = true := by
  rw [word_sender, word_odd_head, List.getD_append_right _ _ _ _ (by rw [length_word])]
  simp [length_word]

theorem length_take_drop (v : List Bool) {a b : ℕ} (h : a + b ≤ v.length) :
    ((v.drop a).take b).length = b := by
  rw [List.length_take, List.length_drop]; omega

theorem exists_sender (k : ℕ) (v : List Bool) (hv : v.length = wSnd k)
    (hb : v.getD (wBase k) false = true) : ∃ s, word (TapeCode.senderCode k) s = v := by
  have hw : wSnd k = wBase k + ((bitsCode (label k)).width + (sndRest k).width) := rfl
  have hL : (bitsCode (label k)).width = label k := LayoutKernel.bits_width' _
  obtain ⟨a, ha⟩ := exists_word_of_full ((bitsCode (label k)).pi (rawRows k))
    (full_pi (full_bits _) _) (v.take (wBase k))
    (by rw [List.length_take]; exact Nat.min_eq_left (by omega))
  obtain ⟨y, hy⟩ := exists_word_of_full (bitsCode (label k)) (full_bits _)
    ((v.drop (wBase k)).take (bitsCode (label k)).width) (length_take_drop v (by omega))
  obtain ⟨c, hc⟩ := exists_word_of_full (sndRest k) (full_sndRest k)
    ((v.drop (wBase k)).drop (bitsCode (label k)).width)
    (by rw [List.length_drop, List.length_drop]; omega)
  have hδ : (batch k).π y = 1 := by
    have hlt : 0 < (bitsCode (label k)).width := by rw [hL]; simp [label]
    have h0 : (word (bitsCode (label k)) y).getD 0 false = true := by
      rw [hy, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
      simp only [hlt, ↓reduceIte, Nat.add_zero]
      rw [← List.getD_eq_getElem?_getD]
      exact hb
    rw [show word (bitsCode (label k)) y =
        List.ofFn (fun i => FS.Asym.Narrow.Overlay.Sender.Delivery.branchBit (y i))
      from FS.Asym.Narrow.BinaryWords.code_bits y] at h0
    rw [List.getD_eq_getElem _ _ (by simp [label])] at h0
    simp only [List.getElem_ofFn] at h0
    exact of_decide_eq_true h0
  refine ⟨(TapeCode.senderEquiv k).symm (a, ⟨y, hδ⟩, c), ?_⟩
  change word (((bitsCode (label k)).pi (rawRows k)).prod ((oddCode k).prod (sndRest k)))
    (a, ⟨y, hδ⟩, c) = v
  rw [word_prod, word_prod]
  change word _ a ++ (word (bitsCode (label k)) y ++ word (sndRest k) c) = v
  rw [ha, hy, hc, List.take_append_drop, List.take_append_drop]

/-! ### The tape -/

variable (Sid : Type) [Global.Session Sid]

/-- **The validity test of a tape word**: the tape width and the first bit of `δ`. -/
def tapeOK (k Q : ℕ) (w : List Bool) : Bool :=
  decide (w.length = (tapeCode Sid k Q).width) && (sndS Sid k Q w).getD (wBase k) false

variable {Sid}

/-- **A decoded word is the word of its tape.** -/
theorem readSome_tape {k Q : ℕ} {w : List Bool} {t : SenderTape Sid k Q}
    (h : readSome (tapeCode Sid k Q) w = some t) : tapeWord Sid k Q t = w :=
  readSome_some _ h

theorem tapeOK_tape {k Q : ℕ} (t : SenderTape Sid k Q) : tapeOK Sid k Q (tapeWord Sid k Q t) = true := by
  rw [tapeOK, sndS_tape, sender_bit, Bool.and_true, decide_eq_true_eq]
  exact length_word _ _

theorem tapeCode_width (k Q : ℕ) : (tapeCode Sid k Q).width = wSeed k Q + (wCols k + (wCoins k +
    (wFor Sid k Q + (wSnd k + (wRcv k + (wFirst k + wMask k)))))) := rfl

/-! ### Full field codes -/

theorem full_bitsRaw (m : ℕ) : Full (BitCode.bits m) := fun b => ⟨b, rfl⟩

theorem full_unit : Full BitCode.unit := fun b => ⟨(), funext fun i => i.elim0⟩

theorem full_dpiFin : (t : ℕ) → {F : Fin t → Type} → (A : (i : Fin t) → BitCode (F i)) →
    (∀ i, Full (A i)) → Full (TapeCode.dpiFin t A)
  | 0, _, _, _ => Wire.full_transfer _ full_unit
  | t + 1, _, A, h => Wire.full_transfer _ (full_prod (h 0) (full_dpiFin t (fun i => A i.succ)
      fun i => h i.succ))

theorem full_dpi {F : Purpose → Type} (A : (d : Purpose) → BitCode (F d)) (h : ∀ d, Full (A d)) :
    Full (TapeCode.dpi A) :=
  Wire.full_transfer _ (full_dpiFin 12 _ fun i => h _)

theorem full_coef {w : ℕ} (hw : w ≠ 0) (m : ℕ) : Full (TapeCode.coefCode hw m) :=
  Wire.full_transfer _ (full_pi (Wire.full_transfer _ (full_bitsRaw w)) m)

theorem full_seed (k m : ℕ) : Full (TapeCode.seedCode k m) := full_dpi _ fun _ => full_coef _ _

theorem full_foreignSeed (k m : ℕ) : Full (TapeCode.foreignSeedCode Sid k m) :=
  full_dpi _ fun _ => full_coef _ _

theorem exists_tape {k Q : ℕ} {w : List Bool} (h : tapeOK Sid k Q w = true) :
    ∃ t : SenderTape Sid k Q, tapeWord Sid k Q t = w := by
  simp only [tapeOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hb⟩ := h
  rw [tapeCode_width] at hl
  have hs := slices_append Sid k Q w
  have r1 : (rest1 k Q w).length = w.length - wSeed k Q := List.length_drop ..
  have r2 : (rest2 k Q w).length = w.length - wSeed k Q - wCols k := by
    rw [rest2, List.length_drop, r1]
  have r3 : (rest3 k Q w).length = w.length - wSeed k Q - wCols k - wCoins k := by
    rw [rest3, List.length_drop, r2]
  have r4 : (rest4 Sid k Q w).length =
      w.length - wSeed k Q - wCols k - wCoins k - wFor Sid k Q := by
    rw [rest4, List.length_drop, r3]
  have r5 : (rest5 Sid k Q w).length =
      w.length - wSeed k Q - wCols k - wCoins k - wFor Sid k Q - wSnd k := by
    rw [rest5, List.length_drop, r4]
  have r6 : (rest6 Sid k Q w).length =
      w.length - wSeed k Q - wCols k - wCoins k - wFor Sid k Q - wSnd k - wRcv k := by
    rw [rest6, List.length_drop, r5]
  have r7 : (rest7 Sid k Q w).length =
      w.length - wSeed k Q - wCols k - wCoins k - wFor Sid k Q - wSnd k - wRcv k - wFirst k := by
    rw [rest7, List.length_drop, r6]
  obtain ⟨x1, h1⟩ := exists_word_of_full (TapeCode.seedCode k (degree k Q)) (full_seed k _)
    (seedS k Q w) (by rw [seedS, List.length_take]; exact Nat.min_eq_left (by omega))
  obtain ⟨x2, h2⟩ := exists_word_of_full (TapeCode.columnsCode k)
    (full_branches (full_pi (full_bits _) _)) (colsS k Q w)
    (by rw [colsS, List.length_take, r1]; exact Nat.min_eq_left (by omega))
  obtain ⟨x3, h3⟩ := exists_word_of_full (TapeCode.coinsCode k)
    (full_branches (full_pi (full_bits _) _)) (coinsS k Q w)
    (by rw [coinsS, List.length_take, r2]; exact Nat.min_eq_left (by omega))
  obtain ⟨x4, h4⟩ := exists_word_of_full (TapeCode.foreignSeedCode Sid k (2 * Q))
    (full_foreignSeed k _) (forS Sid k Q w)
    (by rw [forS, List.length_take, r3]; exact Nat.min_eq_left (by omega))
  obtain ⟨x5, h5⟩ := exists_sender k (sndS Sid k Q w)
    (by rw [sndS, List.length_take, r4]; exact Nat.min_eq_left (by omega)) hb
  obtain ⟨x6, h6⟩ := exists_word_of_full (TapeCode.receiverCode k) (State.full_receiver k)
    (rcvS Sid k Q w) (by rw [rcvS, List.length_take, r5]; exact Nat.min_eq_left (by omega))
  obtain ⟨x7, h7⟩ := exists_word_of_full (Wire.first k) (Wire.full_first k)
    (firstS Sid k Q w) (by rw [firstS, List.length_take, r6]; exact Nat.min_eq_left (by omega))
  obtain ⟨x8, h8⟩ := exists_word_of_full (TapeCode.masksCode k) (Sample.mask_full k)
    (maskS Sid k Q w) (by rw [maskS, r7]; show _ = wMask k; omega)
  refine ⟨⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ?_⟩
  rw [tapeWord_eq]
  dsimp only
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  exact hs.symm

/-- **The validity test is decoding.** -/
theorem tapeOK_iff {k Q : ℕ} {w : List Bool} :
    tapeOK Sid k Q w = true ↔ ∃ t, readSome (tapeCode Sid k Q) w = some t := by
  constructor
  · intro h
    obtain ⟨t, rfl⟩ := exists_tape h
    exact ⟨t, readSome_word _ t⟩
  · rintro ⟨t, ht⟩
    rw [← readSome_tape ht]
    exact tapeOK_tape t

theorem readSome_none {k Q : ℕ} {w : List Bool} (h : tapeOK Sid k Q w = false) :
    readSome (tapeCode Sid k Q) w = none := by
  cases hr : readSome (tapeCode Sid k Q) w with
  | none => rfl
  | some t =>
    have := tapeOK_iff.mpr ⟨t, hr⟩
    rw [h] at this
    exact absurd this Bool.false_ne_true

/-- **The validity test is polynomial time.** -/
theorem tapeOK_ppt {X : Type} {e : X ↪ List Bool} {k Q : X → ℕ} {w : X → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary)
    (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x => tapeOK Sid (k x) (Q x) (w x)) e encBool := by
  have hW : ComputableInPolyTime (fun x => (tapeCode Sid (k x) (Q x)).width) e encUnary :=
    unary_add' (wSeed_ppt hk hQ) (unary_add' (wCols_ppt hk) (unary_add' (wCoins_ppt hk)
      (unary_add' (wFor_ppt Sid hk hQ) (unary_add' (wSnd_ppt hk) (unary_add' (wRcv_ppt hk)
        (unary_add' (wFirst_ppt hk) (wMask_ppt hk)))))))
  exact bool_and' (unary_decide_eq (length_bits_comp hw) hW)
    (bitsGetDWithInput (sndS_ppt Sid hk hQ hw) (wBase_ppt hk) false)

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderBoot
