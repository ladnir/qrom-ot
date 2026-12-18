import QromOT.Grouped.Certified.HonestSlot.CertificateAux.Codec
import QromOT.Grouped.Certified.Honest.InitAux.Codes

/-! # X5b (range): the words of the honest tape code

The boot of the honest-slot machine decodes the tape part of its input with the fixed-width code
`tapeCode Sid k Q` (X4t, `Sender/Tape.lean`) at the format `Q` read from the side word. This file
describes that code on words.

* `InRange c w`: `w` is the word of some value of `c`. `readSome_eq_some` (`readSome c w = some x`
  iff `word c x = w`); `inRange_prod`, `inRange_transfer`, `inRange_full`, `inRange_subtype`.
* `tapeWord_eq`: the tape word is the eight field words side by side, in draw order.
* `dpi_word`, `seed_word`, `foreignSeed_word`: the words of the two seeds are the coefficient
  blocks of the twelve purposes, in tag order (`TableWords.purposes`).
* **`inRange_tape`**: a word is a tape word iff it has `(tapeCode Sid k Q).width` bits and the
  first bit of the label difference (`π δ = δ 0 = 1`, offset `deltaOff k Q`) is set; every other
  field is a full code.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord readWord_word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word word_prod)
open FS.Seeded FS.Growing SenderMachine TapeCode
open Wire (Full word_transfer)

/-! ### Ranges of codes -/

/-- `w` is the word of a value of `c`. -/
def InRange {X : Type} (c : BitCode X) (w : List Bool) : Prop := ∃ x, word c x = w

theorem readSome_eq_some {X : Type} (c : BitCode X) (w : List Bool) (x : X) :
    readSome c w = some x ↔ word c x = w := by
  constructor
  · intro h
    unfold readSome at h
    split at h
    · rename_i hw
      have he := c.enc_dec _ _ h
      apply List.ext_getElem (by rw [length_word, hw])
      intro i h1 h2
      have := congrFun he ⟨i, by rw [length_word] at h1; exact h1⟩
      change (List.ofFn (c.enc x))[i] = w[i]
      simp only [List.getElem_ofFn]
      rw [this]
      rfl
    · simp at h
  · rintro rfl
    exact readSome_word c x

theorem readSome_isSome {X : Type} (c : BitCode X) (w : List Bool) :
    (readSome c w).isSome = true ↔ InRange c w := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    exact ⟨x, (readSome_eq_some c w x).mp hx⟩
  · rintro ⟨x, hx⟩
    rw [(readSome_eq_some c w x).mpr hx]
    rfl

theorem inRange_prod {X Y : Type} (A : BitCode X) (B : BitCode Y) (w : List Bool) :
    InRange (A.prod B) w ↔ InRange A (w.take A.width) ∧ InRange B (w.drop A.width) := by
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    rw [word_prod]
    exact ⟨⟨a, by rw [List.take_left' (length_word A a)]⟩,
      ⟨b, by rw [List.drop_left' (length_word A a)]⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨(a, b), by rw [word_prod]; simp only; rw [ha, hb, List.take_append_drop]⟩

theorem inRange_transfer {X Y : Type} (c : BitCode X) (e : Y ≃ X) (w : List Bool) :
    InRange (c.transfer e) w ↔ InRange c w := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨e y, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨e.symm x, by rw [word_transfer, Equiv.apply_symm_apply]⟩

theorem inRange_full {X : Type} {c : BitCode X} (h : Full c) (w : List Bool) :
    InRange c w ↔ w.length = c.width := by
  constructor
  · rintro ⟨x, rfl⟩
    exact length_word c x
  · intro hw
    obtain ⟨x, hx⟩ := h fun i => w.getD i false
    refine ⟨x, ?_⟩
    apply List.ext_getElem (by rw [length_word, hw])
    intro i h1 h2
    change (List.ofFn (c.enc x))[i] = w[i]
    simp only [List.getElem_ofFn, hx]
    rw [List.getD_eq_getElem _ _ h2]

theorem inRange_subtype {X : Type} (A : BitCode X) (p : X → Prop) [DecidablePred p]
    (w : List Bool) : InRange (subtypeCode A p) w ↔ ∃ x, word A x = w ∧ p x := by
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨x, rfl, hx⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-! ### The label difference -/

theorem inRange_delta (k : ℕ) (u : List Bool) :
    InRange (subtypeCode (bitsCode (label k)) fun δ => (batch k).π δ = 1) u ↔
      u.length = label k ∧ u.getD 0 false = true := by
  rw [inRange_subtype]
  constructor
  · rintro ⟨δ, rfl, hδ⟩
    have h := Sample.word_diff k ⟨δ, hδ⟩
    refine ⟨(length_word _ _).trans (by simp [bitsCode, bitCode]), ?_⟩
    rw [h]
    rfl
  · rintro ⟨hl, h0⟩
    obtain _ | ⟨b, v⟩ := u
    · simp [label] at hl
    · have hb : b = true := h0
      subst hb
      have hv : v.length = (Sample.diffCode k).width := by
        have hw : (Sample.diffCode k).width = tail k := by simp [Sample.diffCode, bitsCode, bitCode]
        simp only [List.length_cons, label] at hl
        omega
      obtain ⟨δ, hδ⟩ := (inRange_full (Sample.diff_full k) v).mpr hv
      refine ⟨δ.1, ?_, δ.2⟩
      rw [Sample.word_diff, hδ]

/-! ### Tuples over the purposes -/

theorem dpiFin_word : (t : ℕ) → {F : Fin t → Type} → (A : (i : Fin t) → BitCode (F i)) →
    (x : (i : Fin t) → F i) → word (dpiFin t A) x = (List.ofFn fun i => word (A i) (x i)).flatten
  | 0, _, _, _ => rfl
  | t + 1, F, A, x => by
    rw [dpiFin, word_transfer]
    erw [word_prod]
    rw [List.ofFn_succ, List.flatten_cons]
    exact congrArg _ (dpiFin_word t (fun i => A i.succ) (fun i => x i.succ))

theorem ofFn_purposes {β : Type} (f : Purpose → β) :
    List.ofFn (fun i : Fin 12 => f (purposeIndex.symm i)) = TableWords.purposes.map f := rfl

theorem dpi_word {F : Purpose → Type} (A : (d : Purpose) → BitCode (F d)) (x : (d : Purpose) → F d) :
    word (dpi A) x = (TableWords.purposes.map fun d => word (A d) (x d)).flatten := by
  rw [dpi, word_transfer, dpiFin_word]
  rfl

/-- The coefficient block of purpose `d` of a local seed. -/
abbrev seedBlock (k m : ℕ) (c : Seed (polyHashes k) m) (d : Purpose) : List Bool :=
  word (coefCode (fieldWidth_ne k d) m) (c d)

variable {Sid : Type} [Global.Session Sid]

variable (Sid) in
/-- The coefficient block of purpose `d` of a foreign seed. -/
abbrev foreignBlock (k m : ℕ) (c : ForeignSeed (polyForeign Sid k) m) (d : Purpose) : List Bool :=
  word (coefCode (foreignWidth_ne (Sid := Sid) k d) m) (c d)

theorem seed_word (k m : ℕ) (c : Seed (polyHashes k) m) :
    word (seedCode k m) c = (TableWords.purposes.map (seedBlock k m c)).flatten :=
  dpi_word _ c

theorem foreignSeed_word (k m : ℕ) (c : ForeignSeed (polyForeign Sid k) m) :
    word (foreignSeedCode Sid k m) c = (TableWords.purposes.map (foreignBlock Sid k m c)).flatten :=
  dpi_word _ c

/-! ### Fullness -/

theorem full_unit : Full BitCode.unit := fun _ => ⟨(), funext fun i => i.elim0⟩

theorem full_dpiFin : (t : ℕ) → {F : Fin t → Type} → (A : (i : Fin t) → BitCode (F i)) →
    (∀ i, Full (A i)) → Full (dpiFin t A)
  | 0, _, _, _ => Wire.full_transfer _ full_unit
  | t + 1, _, A, h =>
    Wire.full_transfer _ (Wire.full_prod (h 0) (full_dpiFin t (fun i => A i.succ) fun _ => h _))

theorem full_dpi {F : Purpose → Type} (A : (d : Purpose) → BitCode (F d)) (h : ∀ d, Full (A d)) :
    Full (dpi A) :=
  Wire.full_transfer _ (full_dpiFin 12 _ fun _ => h _)

theorem full_field {w : ℕ} (hw : w ≠ 0) : Full (fieldCode hw) :=
  Wire.full_transfer _ fun b => ⟨b, rfl⟩

theorem full_coef {w : ℕ} (hw : w ≠ 0) (m : ℕ) : Full (coefCode hw m) :=
  Wire.full_transfer _ (Wire.full_pi (full_field hw) m)

theorem full_seed (k m : ℕ) : Full (seedCode k m) := full_dpi _ fun _ => full_coef _ m

theorem full_foreignSeed (k m : ℕ) : Full (foreignSeedCode Sid k m) :=
  full_dpi _ fun _ => full_coef _ m

theorem full_columns (k : ℕ) : Full (columnsCode k) :=
  Wire.full_branches (Wire.full_pi (Wire.full_bits _) _)

theorem full_coins (k : ℕ) : Full (coinsCode k) :=
  Wire.full_branches (Wire.full_pi (Wire.full_bits _) _)

theorem full_masks (k : ℕ) : Full (masksCode k) :=
  Wire.full_transfer _ (Wire.full_pi (Wire.full_branches (Wire.full_bits _)) _)

theorem full_receiverCode (k : ℕ) : Full (receiverCode k) :=
  Wire.full_transfer _ (Wire.full_prod (Wire.full_pi (Wire.full_bits _) _)
    (Wire.full_prod (Wire.full_pi (Wire.full_bits _) _) (Wire.full_prod
      (Wire.full_pi (Wire.full_bits _) _) (Wire.full_prod (Wire.full_pi (Wire.full_bits _) _)
        (Wire.full_grid _ _)))))

/-! ### The tape word -/

variable (Sid) in
/-- **The tape word**: the eight field words side by side, in draw order. -/
theorem tapeWord_eq (k Q : ℕ) (t : SenderTape Sid k Q) :
    tapeWord Sid k Q t = word (seedCode k (degree k Q)) t.seed ++ (word (columnsCode k) t.columns ++
      (word (coinsCode k) t.coins ++ (word (foreignSeedCode Sid k (2 * Q)) t.foreign ++
      (word (senderCode k) t.sender ++ (word (receiverCode k) t.receiver ++
      (word (Wire.first k) t.first ++ word (masksCode k) t.masks)))))) := by
  rw [tapeWord, tapeCode, word_transfer, show SenderTape.equiv Sid k Q t =
    (t.seed, t.columns, t.coins, t.foreign, t.sender, t.receiver, t.first, t.masks) from rfl]
  simp only [State.word_pair]

/-- The width of the base labels of the sender coins. -/
abbrev baseW (k : ℕ) : ℕ := ((bitsCode (label k)).pi (rawRows k)).width

variable (Sid) in
/-- The offset of the sender coins in a tape word. -/
abbrev sendOff (k Q : ℕ) : ℕ :=
  (seedCode k (degree k Q)).width + ((columnsCode k).width + ((coinsCode k).width +
    (foreignSeedCode Sid k (2 * Q)).width))

variable (Sid) in
/-- The offset of the first bit of the label difference in a tape word. -/
abbrev deltaOff (k Q : ℕ) : ℕ := sendOff Sid k Q + baseW k

/-- The fields of the sender coins after the label difference. -/
abbrev restCode (k : ℕ) := (bitsCode (2 * k)).prod (((bitsCode 0).pi 2).prod
  ((((bitsCode (ecSize k)).pi 2).pi (n k)).prod
    (((Wire.branches (bitsCode (label k))).pi (n k)).prod (bitsCode (n k)))))

/-- **The sender coins on the tape**: the honest sender word with the first bit of the label
difference (`π δ = 1`) restored. -/
theorem senderCode_word (k : ℕ) (s : (shape k).Sender) :
    word (senderCode k) s = (word (State.sender k) s).take (baseW k) ++
      true :: (word (State.sender k) s).drop (baseW k) := by
  have h1 : word (senderCode k) s = word ((bitsCode (label k)).pi (rawRows k)) s.base ++
      (word (bitsCode (label k)) s.difference.1 ++
        word (restCode k) (s.salt, s.offsets, s.coins, s.randomness, s.finalSalt)) := by
    change word (((bitsCode (label k)).pi (rawRows k)).prod
      ((subtypeCode (bitsCode (label k)) fun δ => (batch k).π δ = 1).prod (restCode k)))
        (s.base, s.difference, s.salt, s.offsets, s.coins, s.randomness, s.finalSalt) = _
    simp only [State.word_pair]
    rfl
  have h2 : word (Sample.sendCode k) s = word ((bitsCode (label k)).pi (rawRows k)) s.base ++
      (word (Sample.diffCode k) s.difference ++
        word (restCode k) (s.salt, s.offsets, s.coins, s.randomness, s.finalSalt)) := by
    change word (((bitsCode (label k)).pi (rawRows k)).prod
      ((Sample.diffCode k).prod (restCode k)))
        (s.base, s.difference, s.salt, s.offsets, s.coins, s.randomness, s.finalSalt) = _
    simp only [State.word_pair]
  rw [State.sender_word, h1, h2, Sample.word_diff, List.take_left' (length_word _ _),
    List.drop_left' (length_word _ _)]
  rfl

/-- The receiver coins on the tape are the honest receiver word. -/
theorem receiverCode_word (k : ℕ) (r : (shape k).Receiver) :
    word (receiverCode k) r = word (State.receiver k) r := rfl

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
