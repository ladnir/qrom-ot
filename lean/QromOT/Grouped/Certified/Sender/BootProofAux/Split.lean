import QromOT.Grouped.Certified.Sender.BootProofAux.Tools

/-! # X4b′ (split): the fixed-width layout of the sender tape word

`tapeWord Sid k Q t` is the eight field words side by side (`tapeWord_eq`): local seed, hybrid
columns, key coins, foreign seed, sender coins, receiver coins, first packet, masks. The slices
`seedS … maskS` cut a word at the field widths (`wSeed … wFirst`), by repeated `drop`/`take`;
on a tape word they are the field words (`seedS_tape`, …).

**Validity** (`tapeOK`): a word decodes at `tapeCode Sid k Q` iff it has the tape width and the
first bit of the sender's odd label `δ` is set; every other field code is full
(`tapeOK_iff`). All slices and the test are polynomial time in `(k, Q, w)`.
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
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod length_word HasWidth width_pi width_prod)
open Wire (width_bits width_branches)
open SenderMachine (readSome readSome_word)
open FS.Growing

variable (Sid : Type) [Global.Session Sid]

/-! ### Widths -/

/-- The sum of a function over the twelve purposes, in tag order. -/
def sumP (f : Purpose → ℕ) : ℕ := (TableWords.purposes.map f).sum

theorem sum_univ_purposes (f : Purpose → ℕ) : ∑ d, f d = sumP f := by
  have hu : (Finset.univ : Finset Purpose) = TableWords.purposes.toFinset := by
    ext d; simp [TableWords.mem_purposes d]
  rw [hu, List.sum_toFinset _ (by decide)]
  rfl

theorem sumP_ppt {X : Type} {e : X ↪ List Bool} {f : X → Purpose → ℕ}
    (hf : ∀ d, ComputableInPolyTime (fun x => f x d) e encUnary) :
    ComputableInPolyTime (fun x => sumP (f x)) e encUnary := by
  unfold sumP
  induction TableWords.purposes with
  | nil => exact const 0
  | cons d l ih => exact (unary_add' (hf d) ih).of_enc_eq fun x => by simp

/-- Width of the local seed. -/
abbrev wSeed (k Q : ℕ) : ℕ := (TapeCode.seedCode k (degree k Q)).width
/-- Width of the hybrid columns. -/
abbrev wCols (k : ℕ) : ℕ := (TapeCode.columnsCode k).width
/-- Width of the key coins. -/
abbrev wCoins (k : ℕ) : ℕ := (TapeCode.coinsCode k).width
/-- Width of the foreign seed. -/
abbrev wFor (k Q : ℕ) : ℕ := (TapeCode.foreignSeedCode Sid k (2 * Q)).width
/-- Width of the sender coins. -/
abbrev wSnd (k : ℕ) : ℕ := (TapeCode.senderCode k).width
/-- Width of the receiver coins. -/
abbrev wRcv (k : ℕ) : ℕ := (TapeCode.receiverCode k).width
/-- Width of the first packet. -/
abbrev wFirst (k : ℕ) : ℕ := (Wire.first k).width
/-- Width of the masks. -/
abbrev wMask (k : ℕ) : ℕ := (TapeCode.masksCode k).width
/-- Width of the base labels of the sender coins (the offset of `δ`). -/
abbrev wBase (k : ℕ) : ℕ := ((bitsCode (label k)).pi (rawRows k)).width

theorem wSeed_eq (k Q : ℕ) : wSeed k Q = (2 * Q + 220 * k + 388) * sumP (fieldWidth k) := by
  rw [wSeed, TapeCode.seedCode_width, degree_eq, sum_univ_purposes]

theorem wFor_eq (k Q : ℕ) : wFor Sid k Q = 2 * Q * sumP (foreignWidth Sid k) := by
  rw [wFor, TapeCode.foreignSeedCode_width, sum_univ_purposes]

section Widths
variable {X : Type} {e : X ↪ List Bool} {k Q : X → ℕ} (hk : ComputableInPolyTime k e encUnary)
include hk

theorem wSeed_ppt (hQ : ComputableInPolyTime Q e encUnary) :
    ComputableInPolyTime (fun x => wSeed (k x) (Q x)) e encUnary := by
  have h := unary_mul' (unary_add' (unary_add' (unary_mul' (const 2) hQ)
    (unary_mul' (const 220) hk)) (const 388)) (sumP_ppt fun d => (fieldWidth_ppt d).comp hk)
  exact h.of_enc_eq fun x => by rw [wSeed_eq]; rfl

theorem wFor_ppt (hQ : ComputableInPolyTime Q e encUnary) :
    ComputableInPolyTime (fun x => wFor Sid (k x) (Q x)) e encUnary := by
  have h := unary_mul' (unary_mul' (const 2) hQ) (sumP_ppt fun d => (foreignWidth_ppt (Sid := Sid) d).comp hk)
  exact h.of_enc_eq fun x => by rw [wFor_eq]; rfl

theorem wCols_ppt : ComputableInPolyTime (fun x => wCols (k x)) e encUnary :=
  (width_branches (width_pi (width_bits keySize_ppt) n_ppt) :
    HasWidth TapeCode.columnsCode).comp hk

theorem wCoins_ppt : ComputableInPolyTime (fun x => wCoins (k x)) e encUnary :=
  (width_branches (width_pi (width_bits kcSize_ppt) n_ppt) :
    HasWidth TapeCode.coinsCode).comp hk

theorem wBase_ppt : ComputableInPolyTime (fun x => wBase (k x)) e encUnary :=
  (width_pi (width_bits label_ppt) rawRows_ppt :
    HasWidth fun k => (bitsCode (label k)).pi (rawRows k)).comp hk

theorem wSnd_ppt : ComputableInPolyTime (fun x => wSnd (k x)) e encUnary :=
  (width_prod (width_pi (width_bits label_ppt) rawRows_ppt) (width_prod (width_bits label_ppt)
    (width_prod (width_bits saltSize_ppt) (width_prod (width_pi (width_bits (const 0)) (const 2))
      (width_prod (width_pi (width_pi (width_bits ecSize_ppt) (const 2)) n_ppt)
        (width_prod (width_pi (width_branches (width_bits label_ppt)) n_ppt)
          (width_bits n_ppt)))))) : HasWidth TapeCode.senderCode).comp hk

theorem wRcv_ppt : ComputableInPolyTime (fun x => wRcv (k x)) e encUnary :=
  (State.width_receiver : HasWidth TapeCode.receiverCode).comp hk

theorem wFirst_ppt : ComputableInPolyTime (fun x => wFirst (k x)) e encUnary :=
  Wire.width_first.comp hk

theorem wMask_ppt : ComputableInPolyTime (fun x => wMask (k x)) e encUnary :=
  (Sample.mask_width : HasWidth TapeCode.masksCode).comp hk

end Widths

/-! ### The tape word as eight field words -/

theorem tapeWord_eq {k Q : ℕ} (t : SenderTape Sid k Q) :
    tapeWord Sid k Q t = word (TapeCode.seedCode k (degree k Q)) t.seed ++
      (word (TapeCode.columnsCode k) t.columns ++ (word (TapeCode.coinsCode k) t.coins ++
      (word (TapeCode.foreignSeedCode Sid k (2 * Q)) t.foreign ++
      (word (TapeCode.senderCode k) t.sender ++ (word (TapeCode.receiverCode k) t.receiver ++
      (word (Wire.first k) t.first ++ word (TapeCode.masksCode k) t.masks)))))) := by
  simp only [tapeWord, tapeCode, Wire.word_transfer, word_prod]
  rfl

/-! ### Slices -/

section Slices
variable (k Q : ℕ) (w : List Bool)

/-- The word after the local seed. -/
def rest1 : List Bool := w.drop (wSeed k Q)
/-- The word after the columns. -/
def rest2 : List Bool := (rest1 k Q w).drop (wCols k)
/-- The word after the key coins. -/
def rest3 : List Bool := (rest2 k Q w).drop (wCoins k)
/-- The word after the foreign seed. -/
def rest4 : List Bool := (rest3 k Q w).drop (wFor Sid k Q)
/-- The word after the sender coins. -/
def rest5 : List Bool := (rest4 Sid k Q w).drop (wSnd k)
/-- The word after the receiver coins. -/
def rest6 : List Bool := (rest5 Sid k Q w).drop (wRcv k)
/-- The word after the first packet: the masks. -/
def rest7 : List Bool := (rest6 Sid k Q w).drop (wFirst k)

/-- The local seed slice. -/
def seedS : List Bool := w.take (wSeed k Q)
/-- The columns slice. -/
def colsS : List Bool := (rest1 k Q w).take (wCols k)
/-- The key coins slice. -/
def coinsS : List Bool := (rest2 k Q w).take (wCoins k)
/-- The foreign seed slice. -/
def forS : List Bool := (rest3 k Q w).take (wFor Sid k Q)
/-- The sender coins slice. -/
def sndS : List Bool := (rest4 Sid k Q w).take (wSnd k)
/-- The receiver coins slice. -/
def rcvS : List Bool := (rest5 Sid k Q w).take (wRcv k)
/-- The first packet slice. -/
def firstS : List Bool := (rest6 Sid k Q w).take (wFirst k)
/-- The masks slice. -/
def maskS : List Bool := rest7 Sid k Q w

theorem slices_append : w = seedS k Q w ++ (colsS k Q w ++ (coinsS k Q w ++ (forS Sid k Q w ++
    (sndS Sid k Q w ++ (rcvS Sid k Q w ++ (firstS Sid k Q w ++ maskS Sid k Q w)))))) := by
  simp only [seedS, colsS, coinsS, forS, sndS, rcvS, firstS, maskS, rest7, rest6, rest5, rest4,
    rest3, rest2, rest1, List.take_append_drop]

end Slices

section OnTape
variable {Sid} {k Q : ℕ} (t : SenderTape Sid k Q)

theorem rest1_tape : rest1 k Q (tapeWord Sid k Q t) = word (TapeCode.columnsCode k) t.columns ++
    (word (TapeCode.coinsCode k) t.coins ++ (word (TapeCode.foreignSeedCode Sid k (2 * Q)) t.foreign ++
    (word (TapeCode.senderCode k) t.sender ++ (word (TapeCode.receiverCode k) t.receiver ++
    (word (Wire.first k) t.first ++ word (TapeCode.masksCode k) t.masks))))) := by
  rw [rest1, tapeWord_eq]; exact drop_append_of (length_word _ _)

theorem rest2_tape : rest2 k Q (tapeWord Sid k Q t) = word (TapeCode.coinsCode k) t.coins ++
    (word (TapeCode.foreignSeedCode Sid k (2 * Q)) t.foreign ++
    (word (TapeCode.senderCode k) t.sender ++ (word (TapeCode.receiverCode k) t.receiver ++
    (word (Wire.first k) t.first ++ word (TapeCode.masksCode k) t.masks)))) := by
  rw [rest2, rest1_tape]; exact drop_append_of (length_word _ _)

theorem rest3_tape : rest3 k Q (tapeWord Sid k Q t) =
    word (TapeCode.foreignSeedCode Sid k (2 * Q)) t.foreign ++
    (word (TapeCode.senderCode k) t.sender ++ (word (TapeCode.receiverCode k) t.receiver ++
    (word (Wire.first k) t.first ++ word (TapeCode.masksCode k) t.masks))) := by
  rw [rest3, rest2_tape]; exact drop_append_of (length_word _ _)

theorem rest4_tape : rest4 Sid k Q (tapeWord Sid k Q t) =
    word (TapeCode.senderCode k) t.sender ++ (word (TapeCode.receiverCode k) t.receiver ++
    (word (Wire.first k) t.first ++ word (TapeCode.masksCode k) t.masks)) := by
  rw [rest4, rest3_tape]; exact drop_append_of (length_word _ _)

theorem rest5_tape : rest5 Sid k Q (tapeWord Sid k Q t) =
    word (TapeCode.receiverCode k) t.receiver ++
    (word (Wire.first k) t.first ++ word (TapeCode.masksCode k) t.masks) := by
  rw [rest5, rest4_tape]; exact drop_append_of (length_word _ _)

theorem rest6_tape : rest6 Sid k Q (tapeWord Sid k Q t) =
    word (Wire.first k) t.first ++ word (TapeCode.masksCode k) t.masks := by
  rw [rest6, rest5_tape]; exact drop_append_of (length_word _ _)

theorem seedS_tape : seedS k Q (tapeWord Sid k Q t) = word (TapeCode.seedCode k (degree k Q)) t.seed := by
  rw [seedS, tapeWord_eq]; exact take_append_of (length_word _ _)

theorem colsS_tape : colsS k Q (tapeWord Sid k Q t) = word (TapeCode.columnsCode k) t.columns := by
  rw [colsS, rest1_tape]; exact take_append_of (length_word _ _)

theorem coinsS_tape : coinsS k Q (tapeWord Sid k Q t) = word (TapeCode.coinsCode k) t.coins := by
  rw [coinsS, rest2_tape]; exact take_append_of (length_word _ _)

theorem forS_tape : forS Sid k Q (tapeWord Sid k Q t) =
    word (TapeCode.foreignSeedCode Sid k (2 * Q)) t.foreign := by
  rw [forS, rest3_tape]; exact take_append_of (length_word _ _)

theorem sndS_tape : sndS Sid k Q (tapeWord Sid k Q t) = word (TapeCode.senderCode k) t.sender := by
  rw [sndS, rest4_tape]; exact take_append_of (length_word _ _)

theorem rcvS_tape : rcvS Sid k Q (tapeWord Sid k Q t) = word (TapeCode.receiverCode k) t.receiver := by
  rw [rcvS, rest5_tape]; exact take_append_of (length_word _ _)

theorem firstS_tape : firstS Sid k Q (tapeWord Sid k Q t) = word (Wire.first k) t.first := by
  rw [firstS, rest6_tape]; exact take_append_of (length_word _ _)

theorem maskS_tape : maskS Sid k Q (tapeWord Sid k Q t) = word (TapeCode.masksCode k) t.masks := by
  rw [maskS, rest7, rest6_tape]; exact drop_append_of (length_word _ _)

end OnTape

section SlicePPT
variable {X : Type} {e : X ↪ List Bool} {k Q : X → ℕ} {w : X → List Bool}
  (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary)
  (hw : ComputableInPolyTime w e encBits)
include hk hQ hw

theorem rest1_ppt : ComputableInPolyTime (fun x => rest1 (k x) (Q x) (w x)) e encBits :=
  bitsDropWithInput hw (wSeed_ppt hk hQ)
theorem rest2_ppt : ComputableInPolyTime (fun x => rest2 (k x) (Q x) (w x)) e encBits :=
  bitsDropWithInput (rest1_ppt hk hQ hw) (wCols_ppt hk)
theorem rest3_ppt : ComputableInPolyTime (fun x => rest3 (k x) (Q x) (w x)) e encBits :=
  bitsDropWithInput (rest2_ppt hk hQ hw) (wCoins_ppt hk)
theorem rest4_ppt : ComputableInPolyTime (fun x => rest4 Sid (k x) (Q x) (w x)) e encBits :=
  bitsDropWithInput (rest3_ppt hk hQ hw) (wFor_ppt Sid hk hQ)
theorem rest5_ppt : ComputableInPolyTime (fun x => rest5 Sid (k x) (Q x) (w x)) e encBits :=
  bitsDropWithInput (rest4_ppt Sid hk hQ hw) (wSnd_ppt hk)
theorem rest6_ppt : ComputableInPolyTime (fun x => rest6 Sid (k x) (Q x) (w x)) e encBits :=
  bitsDropWithInput (rest5_ppt Sid hk hQ hw) (wRcv_ppt hk)

theorem seedS_ppt : ComputableInPolyTime (fun x => seedS (k x) (Q x) (w x)) e encBits :=
  bitsTakeWithInput hw (wSeed_ppt hk hQ)
theorem colsS_ppt : ComputableInPolyTime (fun x => colsS (k x) (Q x) (w x)) e encBits :=
  bitsTakeWithInput (rest1_ppt hk hQ hw) (wCols_ppt hk)
theorem coinsS_ppt : ComputableInPolyTime (fun x => coinsS (k x) (Q x) (w x)) e encBits :=
  bitsTakeWithInput (rest2_ppt hk hQ hw) (wCoins_ppt hk)
theorem forS_ppt : ComputableInPolyTime (fun x => forS Sid (k x) (Q x) (w x)) e encBits :=
  bitsTakeWithInput (rest3_ppt hk hQ hw) (wFor_ppt Sid hk hQ)
theorem sndS_ppt : ComputableInPolyTime (fun x => sndS Sid (k x) (Q x) (w x)) e encBits :=
  bitsTakeWithInput (rest4_ppt Sid hk hQ hw) (wSnd_ppt hk)
theorem rcvS_ppt : ComputableInPolyTime (fun x => rcvS Sid (k x) (Q x) (w x)) e encBits :=
  bitsTakeWithInput (rest5_ppt Sid hk hQ hw) (wRcv_ppt hk)
theorem firstS_ppt : ComputableInPolyTime (fun x => firstS Sid (k x) (Q x) (w x)) e encBits :=
  bitsTakeWithInput (rest6_ppt Sid hk hQ hw) (wFirst_ppt hk)
theorem maskS_ppt : ComputableInPolyTime (fun x => maskS Sid (k x) (Q x) (w x)) e encBits :=
  bitsDropWithInput (rest6_ppt Sid hk hQ hw) (wFirst_ppt hk)

end SlicePPT

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderBoot
