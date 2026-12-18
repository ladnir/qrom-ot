import QromOT.Grouped.Certified.Controller.StateAux.Memory
import QromOT.Grouped.Certified.Honest.StateAux.TapeSlots

/-! # X3s1: field slots of the simulator tape

One `State.Slot tape` per field of `Sim.Tape` (`tapeR`, `tapeS`, `tapeKeys`, `tapeK`, `tapeZ`,
`tapeH`, `tapeTags`, `tapePads`, `tapeCorrection`), with the structure projection as getter and
the structure update as setter.

The receiver and sender blocks of X2a's tape code have the same words as X2s's honest tape codes
(`recvCode_eq`, `sendCode_word`), so `Slot.recode` re-expresses them as slots with the honest
field codes (`tapeRecv`, `tapeSend`); these compose with X2s's `rcvSlot*` and `sndSlot*`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.SimState
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform CertifiedFixedCodec
open State (Slot)
open State.Slot

/-! ## Re-coding a slot by a code with the same words -/

/-- Replace the field code of a slot by a code with the same words. -/
def _root_.QromOT.BatchOT.Grouped.Lattice.FourWay.State.Slot.recode {M F : ℕ → Type}
    {code : ∀ k, BitCode (M k)} (s : Slot code F) (c : ∀ k, BitCode (F k)) (hw : HasWidth c)
    (x0 : ∀ k, F k) (hword : ∀ k x, word (c k) x = word (s.field k) x) : Slot code F where
  field := c
  get := s.get
  set := s.set
  off := s.off
  off_ppt := s.off_ppt
  width := hw
  fits k := by
    have h : (c k).width = (s.field k).width := by
      rw [← length_word (c k) (x0 k), hword, length_word]
    rw [h]; exact s.fits k
  slice_word k m := by
    have h : (c k).width = (s.field k).width := by
      rw [← length_word (c k) (x0 k), hword, length_word]
    rw [h, hword]; exact s.slice_word k m
  put_word k m v := by
    have h : (c k).width = (s.field k).width := by
      rw [← length_word (c k) (x0 k), hword, length_word]
    rw [h, hword]; exact s.put_word k m v

/-! ## X2a's tape blocks are X2s's honest tape codes -/

theorem recvCode_eq (k : ℕ) : Sample.recvCode k = State.receiver k := by
  unfold Sample.recvCode State.receiver
  rfl

theorem diffCode_eq (k : ℕ) : Sample.diffCode k = State.odd k := by
  unfold Sample.diffCode State.odd
  rfl

theorem sendCode_word (k : ℕ) (s : (shape k).Sender) :
    word (Sample.sendCode k) s = word (State.sender k) s := by
  unfold Sample.sendCode State.sender Sample.sendTuple State.senderTuple State.sndOffsets
    State.sndCoins
  simp only [Wire.word_transfer, diffCode_eq]
  repeat erw [CertifiedPartyUniform.word_prod]

/-! ## Field codes of the tape (X2a's blocks, at the field types) -/

def tR (k : ℕ) : BitCode (shape k).Receiver := Sample.recvCode k
def tS (k : ℕ) : BitCode (shape k).Sender := Sample.sendCode k
def tKeys (k : ℕ) : BitCode ((shape k).G → (shape k).A → (batch k).KeyCoins) :=
  Sample.branchGrid k (bitsCode (kcSize k))
def tFirst (k : ℕ) : BitCode (shape k).First := Wire.first k
def tMasks (k : ℕ) : BitCode (shape k).Masks := Sample.maskCode k
def tH (k : ℕ) : BitCode (BitVec (batch k).wb) := bvCode (digestSize k)
def tTags (k : ℕ) : BitCode ((batch k).Check → ZMod 2) := bitsCode (count k)
def tPads (k : ℕ) : BitCode (Fin (batch k).n → (batch k).M) := gridCode (n k) (n k)
def tCorr (k : ℕ) : BitCode (batch k).Choice := bitsCode (n k)

theorem width_tR : HasWidth tR := Sample.recv_width
theorem width_tS : HasWidth tS := Sample.send_width
theorem width_tKeys : HasWidth tKeys := Sample.branchGrid_width (Wire.width_bits kcSize_ppt)
theorem width_tFirst : HasWidth tFirst := Wire.width_first
theorem width_tMasks : HasWidth tMasks := Sample.mask_width
theorem width_tH : HasWidth tH := Sample.bv_width
theorem width_tTags : HasWidth tTags := Wire.width_bits count_ppt
theorem width_tPads : HasWidth tPads := Wire.width_grid n_ppt n_ppt
theorem width_tCorr : HasWidth tCorr := Wire.width_bits n_ppt

private abbrev P9 (k : ℕ) := (tPads k).prod (tCorr k)
private abbrev P8 (k : ℕ) := (tTags k).prod (P9 k)
private abbrev P7 (k : ℕ) := (tH k).prod (P8 k)
private abbrev P6 (k : ℕ) := (tMasks k).prod (P7 k)
private abbrev P5 (k : ℕ) := (tFirst k).prod (P6 k)
private abbrev P4 (k : ℕ) := (tKeys k).prod (P5 k)
private abbrev P3 (k : ℕ) := (tS k).prod (P4 k)

private theorem wP9 : HasWidth P9 := width_prod width_tPads width_tCorr
private theorem wP8 : HasWidth P8 := width_prod width_tTags wP9
private theorem wP7 : HasWidth P7 := width_prod width_tH wP8
private theorem wP6 : HasWidth P6 := width_prod width_tMasks wP7
private theorem wP5 : HasWidth P5 := width_prod width_tFirst wP6
private theorem wP4 : HasWidth P4 := width_prod width_tKeys wP5
private theorem wP3 : HasWidth P3 := width_prod width_tS wP4

private def u3 := snd tR P3 width_tR wP3
private def u4 := u3.comp (snd tS P4 width_tS wP4)
private def u5 := u4.comp (snd tKeys P5 width_tKeys wP5)
private def u6 := u5.comp (snd tFirst P6 width_tFirst wP6)
private def u7 := u6.comp (snd tMasks P7 width_tMasks wP7)
private def u8 := u7.comp (snd tH P8 width_tH wP8)
private def u9 := u8.comp (snd tTags P9 width_tTags wP9)

/-! ## The nine tape fields -/

def tapeR : Slot tape (fun k => (shape k).Receiver) :=
  ((fst tR P3 width_tR).transfer Sample.tapeEquiv).congr
    (fun _ t => t.r) (fun _ t v => {t with r := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def tapeS : Slot tape (fun k => (shape k).Sender) :=
  ((u3.comp (fst tS P4 width_tS)).transfer Sample.tapeEquiv).congr
    (fun _ t => t.s) (fun _ t v => {t with s := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def tapeKeys : Slot tape (fun k => (shape k).G → (shape k).A → (batch k).KeyCoins) :=
  ((u4.comp (fst tKeys P5 width_tKeys)).transfer Sample.tapeEquiv).congr
    (fun _ t => t.keys) (fun _ t v => {t with keys := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def tapeK : Slot tape (fun k => (shape k).First) :=
  ((u5.comp (fst tFirst P6 width_tFirst)).transfer Sample.tapeEquiv).congr
    (fun _ t => t.k) (fun _ t v => {t with k := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def tapeZ : Slot tape (fun k => (shape k).Masks) :=
  ((u6.comp (fst tMasks P7 width_tMasks)).transfer Sample.tapeEquiv).congr
    (fun _ t => t.z) (fun _ t v => {t with z := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def tapeH : Slot tape (fun k => BitVec (batch k).wb) :=
  ((u7.comp (fst tH P8 width_tH)).transfer Sample.tapeEquiv).congr
    (fun _ t => t.h) (fun _ t v => {t with h := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def tapeTags : Slot tape (fun k => (batch k).Check → ZMod 2) :=
  ((u8.comp (fst tTags P9 width_tTags)).transfer Sample.tapeEquiv).congr
    (fun _ t => t.tags) (fun _ t v => {t with tags := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def tapePads : Slot tape (fun k => Fin (batch k).n → (batch k).M) :=
  ((u9.comp (fst tPads tCorr width_tPads)).transfer Sample.tapeEquiv).congr
    (fun _ t => t.pads) (fun _ t v => {t with pads := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def tapeCorrection : Slot tape (fun k => (batch k).Choice) :=
  ((u9.comp (snd tPads tCorr width_tPads width_tCorr)).transfer Sample.tapeEquiv).congr
    (fun _ t => t.correction) (fun _ t v => {t with correction := v})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

/-! ## The party blocks with X2s's honest tape codes -/

/-- The receiver block, with field code `State.receiver`. -/
def tapeRecv : Slot tape (fun k => (shape k).Receiver) :=
  tapeR.recode State.receiver State.width_receiver State.receiverDefault.val
    fun k x => by rw [← recvCode_eq]; rfl

/-- The sender block, with field code `State.sender`. -/
def tapeSend : Slot tape (fun k => (shape k).Sender) :=
  tapeS.recode State.sender State.width_sender State.senderDefault.val
    fun k x => (sendCode_word k x).symm

@[simp] theorem tapeRecv_get (k : ℕ) (t : Sim.Tape (shape k)) : tapeRecv.get k t = t.r := rfl
@[simp] theorem tapeSend_get (k : ℕ) (t : Sim.Tape (shape k)) : tapeSend.get k t = t.s := rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay.SimState
