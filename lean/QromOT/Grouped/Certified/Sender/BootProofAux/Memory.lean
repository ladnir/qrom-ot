import QromOT.Grouped.Certified.Sender.BootProofAux.Banks

/-! # X4b′ (memory): the memory word of a tape, from the tape word

`t.memory b` holds the receiver coins with the key coins of column `b`, the pads restored from the
masks and the first packet, the sender coins, and the default values of the other fields. Its word
(`State.memory_word`) is cut from the slices of the tape word:

* the choice digits, the matrix seed: copied from the receiver slice;
* the key coins: the block of branch `b` in the coins slice;
* the pads `z`: per group, the block of the chosen branch in the group's mask block;
* the pads `l`: per group, the first pad of the view of the packet data at the chosen branch;
* the sender coins: the sender slice without the leading bit of the odd label;
* the tail: the tail of the default memory word.

`memW_tape`: on a tape word, the word of `t.memory b`; `memW_ppt`: polynomial time.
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
open LayoutKernel (blockWord blockWord_ppt block_pi branchWord branchWord_ppt branches_block
  branchIndex viewWord viewWord_ppt viewWord_fst)
open StartAux (groupAt)
open FS.Growing

/-! ### Widths -/

/-- Widths of the receiver fields and of the sender coins. -/
abbrev cW (k : ℕ) := (State.rcvChoice k).width
abbrev kW (k : ℕ) := (State.rcvKey k).width
abbrev pW (k : ℕ) := (State.rcvPad k).width
abbrev padW (k : ℕ) := (bitsCode (n k * 2)).width
abbrev mrowW (k : ℕ) := (Wire.branches (bitsCode (n k * 2))).width
abbrev packW (k : ℕ) := (Wire.packet k).width
abbrev rW (k : ℕ) := (State.receiver k).width
abbrev sW (k : ℕ) := (State.sender k).width

section Widths
variable {X : Type} {e : X ↪ List Bool} {k : X → ℕ} (hk : ComputableInPolyTime k e encUnary)
include hk
theorem cW_ppt : ComputableInPolyTime (fun x => cW (k x)) e encUnary := State.uniform_rcvChoice.width.comp hk
theorem kW_ppt : ComputableInPolyTime (fun x => kW (k x)) e encUnary := State.uniform_rcvKey.width.comp hk
theorem pW_ppt : ComputableInPolyTime (fun x => pW (k x)) e encUnary := State.uniform_rcvPad.width.comp hk
theorem padW_ppt : ComputableInPolyTime (fun x => padW (k x)) e encUnary :=
  (Wire.width_bits padSize_ppt : HasWidth fun k => bitsCode (n k * 2)).comp hk
theorem mrowW_ppt : ComputableInPolyTime (fun x => mrowW (k x)) e encUnary :=
  (Wire.width_branches (Wire.width_bits padSize_ppt) :
    HasWidth fun k => Wire.branches (bitsCode (n k * 2))).comp hk
theorem packW_ppt : ComputableInPolyTime (fun x => packW (k x)) e encUnary := Wire.width_packet.comp hk
theorem rW_ppt : ComputableInPolyTime (fun x => rW (k x)) e encUnary := State.width_receiver.comp hk
theorem sW_ppt : ComputableInPolyTime (fun x => sW (k x)) e encUnary := State.width_sender.comp hk
end Widths

/-! ### The words -/

variable (Sid : Type) [Global.Session Sid]
variable (k Q : ℕ) (w : List Bool)

/-- The choice digits. -/
def choiceW : List Bool := (rcvS Sid k Q w).take (cW k)

/-- The choice digit word of group `i`. -/
def digitAt (i : ℕ) : List Bool := blockWord (bitsCode 2).width i (choiceW Sid k Q w)

/-- The key coins of column `b`. -/
def keyMemW (b : Layout.Digit) : List Bool :=
  blockWord (kW k) (branchIndex (word digitCode b)) (coinsS k Q w)

/-- The restored pads `z`. -/
def zMemW : List Bool :=
  ((List.range (n k)).map fun i =>
    branchWord (padW k, digitAt Sid k Q w i, blockWord (mrowW k) i (maskS Sid k Q w))).flatten

/-- The restored pads `l`. -/
def lMemW : List Bool :=
  ((List.range (n k)).map fun i =>
    (viewWord (k, digitAt Sid k Q w i,
      (blockWord (packW k) i (firstS Sid k Q w)).drop (keySize k))).take (n k * 2)).flatten

/-- The matrix seed of the receiver coins. -/
def matMemW : List Bool :=
  ((((rcvS Sid k Q w).drop (cW k)).drop (kW k)).drop (pW k)).drop (pW k)

/-- **The receiver word of the memory.** -/
def rcvMemW (b : Layout.Digit) : List Bool :=
  choiceW Sid k Q w ++ (keyMemW k Q w b ++ (zMemW Sid k Q w ++ (lMemW Sid k Q w ++ matMemW Sid k Q w)))

/-- **The sender word of the memory**: the sender coins without the leading bit of the label. -/
def sndMemW : List Bool := (sndS Sid k Q w).take (wBase k) ++ (sndS Sid k Q w).drop (wBase k + 1)

/-- The tail of the default memory word. -/
def tailW : List Bool :=
  (word (State.memoryCode k) (State.memoryDefault.val k)).drop (rW k + sW k)

/-- **The memory word.** -/
def memW (b : Layout.Digit) : List Bool :=
  rcvMemW Sid k Q w b ++ (sndMemW Sid k Q w ++ tailW k)

/-! ### Exactness -/

variable {Sid k Q}

theorem word_tapeReceiver (r : (shape k).Receiver) :
    word (TapeCode.receiverCode k) r = word (State.rcvChoice k) r.choice ++
      (word (State.rcvKey k) r.key ++ (word (State.rcvPad k) r.z ++
        (word (State.rcvPad k) r.l ++ word (State.rcvMatrix k) r.matrix))) := by
  rw [TapeCode.receiverCode, Wire.word_transfer, word_prod, word_prod, word_prod, word_prod]
  rfl

theorem word_stateReceiver (r : (shape k).Receiver) :
    word (State.receiver k) r = word (State.rcvChoice k) r.choice ++
      (word (State.rcvKey k) r.key ++ (word (State.rcvPad k) r.z ++
        (word (State.rcvPad k) r.l ++ word (State.rcvMatrix k) r.matrix))) := by
  rw [State.receiver, Wire.word_transfer, State.receiverTuple, word_prod, word_prod, word_prod,
    word_prod]
  rfl

theorem word_stateSender (s : (shape k).Sender) :
    word (State.sender k) s = word ((bitsCode (label k)).pi (rawRows k)) s.base ++
      (word (Sample.diffCode k) s.difference ++ word (sndRest k) (sndRestOf s)) := by
  rw [State.sender, Wire.word_transfer, State.senderTuple, word_prod, word_prod]
  rfl

variable (t : SenderTape Sid k Q)

theorem choiceW_tape : choiceW Sid k Q (tapeWord Sid k Q t) = word (State.rcvChoice k) t.receiver.choice := by
  rw [choiceW, rcvS_tape, word_tapeReceiver]
  exact take_append_of (length_word _ _)

theorem matMemW_tape : matMemW Sid k Q (tapeWord Sid k Q t) = word (State.rcvMatrix k) t.receiver.matrix := by
  rw [matMemW, rcvS_tape, word_tapeReceiver, drop_append_of (length_word _ _),
    drop_append_of (length_word _ _), drop_append_of (length_word _ _),
    drop_append_of (length_word _ _)]

theorem groupAt_val {i : ℕ} (hi : i < n k) : (groupAt k i : ℕ) = i := by
  simp [groupAt, hi]

theorem digitAt_tape {i : ℕ} (hi : i < n k) :
    digitAt Sid k Q (tapeWord Sid k Q t) i = word digitCode (t.receiver.choice (groupAt k i)) := by
  rw [digitAt, choiceW_tape]
  conv_lhs => rw [← groupAt_val hi]
  exact block_pi (bitsCode 2) t.receiver.choice (groupAt k i)

theorem keyMemW_tape (b : Layout.Digit) :
    keyMemW k Q (tapeWord Sid k Q t) b = word (State.rcvKey k) (t.coins b) := by
  rw [keyMemW, coinsS_tape]
  exact branches_block ((bitsCode (kcSize k)).pi (n k)) t.coins b

theorem zMemW_tape : zMemW Sid k Q (tapeWord Sid k Q t) =
    word (State.rcvPad k) (project t.receiver t.masks) := by
  rw [zMemW, State.rcvPad, Certified.word_pi, ofFn_groupAt]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < n k := List.mem_range.mp hi
  rw [digitAt_tape t hi', maskS_tape]
  have hm : blockWord (mrowW k) i (word (TapeCode.masksCode k) t.masks) =
      word (Wire.branches (bitsCode (n k * 2))) (fun a => t.masks (groupAt k i, a)) := by
    conv_lhs => rw [← groupAt_val hi']
    exact block_pi (Wire.branches (bitsCode (n k * 2))) (Function.curry t.masks) (groupAt k i)
  rw [hm]
  exact branches_block (bitsCode (n k * 2)) _ _

theorem lMemW_tape : lMemW Sid k Q (tapeWord Sid k Q t) =
    word (State.rcvPad k) (innerPads t.receiver t.first) := by
  rw [lMemW, State.rcvPad, Certified.word_pi, ofFn_groupAt]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < n k := List.mem_range.mp hi
  rw [digitAt_tape t hi', firstS_tape]
  have hp : blockWord (packW k) i (word (Wire.first k) t.first) =
      word (batch k).keyCode (t.first (groupAt k i)).1 ++
        word (LayoutKernel.dataCode k) (t.first (groupAt k i)).2 := by
    conv_lhs => rw [← groupAt_val hi']
    exact (block_pi (Wire.packet k) t.first (groupAt k i)).trans (word_prod _ _ _)
  have hkey : (word (batch k).keyCode (t.first (groupAt k i)).1).length = keySize k := by
    rw [length_word]; exact Nat.mul_one _
  rw [hp, drop_append_of hkey]
  exact viewWord_fst k _ _

theorem rcvMemW_tape (b : Layout.Digit) :
    rcvMemW Sid k Q (tapeWord Sid k Q t) b = word (State.receiver k) (t.memory b).r := by
  rw [rcvMemW, word_stateReceiver, choiceW_tape, keyMemW_tape, zMemW_tape, lMemW_tape,
    matMemW_tape]
  rfl

theorem drop_cons_after {A D : List Bool} {m : ℕ} (b : Bool) (h : A.length = m) :
    (A ++ (b :: D)).drop (m + 1) = D := by
  subst h; simp

theorem sndMemW_tape : sndMemW Sid k Q (tapeWord Sid k Q t) = word (State.sender k) t.sender := by
  rw [sndMemW, sndS_tape, word_sender, word_odd_head, word_stateSender,
    take_append_of (length_word _ _)]
  congr 1
  exact drop_cons_after true (length_word _ _)

theorem drop_two {A B C : List Bool} {a b : ℕ} (hA : A.length = a) (hB : B.length = b) :
    (A ++ (B ++ C)).drop (a + b) = C := by
  rw [← List.append_assoc]
  exact drop_append_of (by rw [List.length_append, hA, hB])

/-- **The memory word of a tape**, from the tape word. -/
theorem memW_tape (b : Layout.Digit) :
    memW Sid k Q (tapeWord Sid k Q t) b = word (memoryCodeX2.code k) (t.memory b) := by
  rw [memW, rcvMemW_tape, sndMemW_tape, tailW, memoryCodeX2_code, State.memory_word,
    State.memory_word]
  simp only [List.append_assoc]
  rw [drop_two (length_word _ _) (length_word _ _)]
  rfl

/-! ### Polynomial time -/

section PPT
variable {X : Type} {e : X ↪ List Bool} {k Q : X → ℕ} {w : X → List Bool}
  (hk : ComputableInPolyTime k e encUnary) (hQ : ComputableInPolyTime Q e encUnary)
  (hw : ComputableInPolyTime w e encBits)
include hk hQ hw

theorem choiceW_ppt : ComputableInPolyTime (fun x => choiceW Sid (k x) (Q x) (w x)) e encBits :=
  bitsTakeWithInput (rcvS_ppt Sid hk hQ hw) (cW_ppt hk)

theorem digitAt_ppt {i : X → ℕ} (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => digitAt Sid (k x) (Q x) (w x) (i x)) e encBits :=
  blockWord_ppt (const _) hi (choiceW_ppt hk hQ hw)

theorem keyMemW_ppt (b : Layout.Digit) :
    ComputableInPolyTime (fun x => keyMemW (k x) (Q x) (w x) b) e encBits :=
  blockWord_ppt (kW_ppt hk) (const _) (coinsS_ppt hk hQ hw)

theorem zMemW_ppt : ComputableInPolyTime (fun x => zMemW Sid (k x) (Q x) (w x)) e encBits := by
  have p := fst e encUnary
  have j := snd e encUnary
  have hk' := hk.comp p
  have hQ' := hQ.comp p
  have hw' := hw.comp p
  exact flatTab_ppt (n_ppt.comp hk) (branchWord_ppt.comp ((padW_ppt hk').prod
    ((digitAt_ppt hk' hQ' hw' j).prod (blockWord_ppt (mrowW_ppt hk') j (maskS_ppt Sid hk' hQ' hw')))))

theorem lMemW_ppt : ComputableInPolyTime (fun x => lMemW Sid (k x) (Q x) (w x)) e encBits := by
  have p := fst e encUnary
  have j := snd e encUnary
  have hk' := hk.comp p
  have hQ' := hQ.comp p
  have hw' := hw.comp p
  exact flatTab_ppt (n_ppt.comp hk) (bitsTakeWithInput (viewWord_ppt.comp (hk'.prod
    ((digitAt_ppt hk' hQ' hw' j).prod (bitsDropWithInput (blockWord_ppt (packW_ppt hk') j
      (firstS_ppt Sid hk' hQ' hw')) (keySize_ppt.comp hk'))))) (unary_mul' (n_ppt.comp hk') (const 2)))

theorem matMemW_ppt : ComputableInPolyTime (fun x => matMemW Sid (k x) (Q x) (w x)) e encBits :=
  bitsDropWithInput (bitsDropWithInput (bitsDropWithInput (bitsDropWithInput (rcvS_ppt Sid hk hQ hw)
    (cW_ppt hk)) (kW_ppt hk)) (pW_ppt hk)) (pW_ppt hk)

theorem sndMemW_ppt : ComputableInPolyTime (fun x => sndMemW Sid (k x) (Q x) (w x)) e encBits :=
  bitsAppend (bitsTakeWithInput (sndS_ppt Sid hk hQ hw) (wBase_ppt hk))
    (bitsDropWithInput (sndS_ppt Sid hk hQ hw) (unary_add' (wBase_ppt hk) (const 1)))

omit hQ hw in
theorem tailW_ppt : ComputableInPolyTime (fun x => tailW (k x)) e encBits :=
  bitsDropWithInput (memoryCodeX2.dflt_ppt.comp hk) (unary_add' (rW_ppt hk) (sW_ppt hk))

/-- **The memory word is polynomial time.** -/
theorem memW_ppt (b : Layout.Digit) :
    ComputableInPolyTime (fun x => memW Sid (k x) (Q x) (w x) b) e encBits :=
  bitsAppend (bitsAppend (choiceW_ppt hk hQ hw) (bitsAppend (keyMemW_ppt hk hQ hw b)
    (bitsAppend (zMemW_ppt hk hQ hw) (bitsAppend (lMemW_ppt hk hQ hw) (matMemW_ppt hk hQ hw)))))
    (bitsAppend (sndMemW_ppt hk hQ hw) (tailW_ppt hk))

end PPT

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderBoot
