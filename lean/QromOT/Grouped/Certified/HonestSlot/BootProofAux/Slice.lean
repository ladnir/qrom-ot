import QromOT.Grouped.Certified.HonestSlot.BootProofAux.Range

/-! # X5b (slice): the fields of a tape word

On a tape word `tapeWord Sid k Q t` (`tapeWord_eq`), the field words of the tape are slices at
fixed offsets: `slice o l w = (w.drop o).take l`. Offsets are sums of code widths, right-nested
(`sendOff Sid k Q` for the sender coins).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word)
open FS.Seeded FS.Growing SenderMachine TapeCode

/-- The slice of `l` bits at offset `o`. -/
def slice (o l : ℕ) (w : List Bool) : List Bool := (w.drop o).take l

theorem slice_app (L A R : List Bool) (o l : ℕ) (ho : L.length = o) (hl : A.length = l) :
    slice o l (L ++ (A ++ R)) = A := by
  subst ho hl
  rw [slice, List.drop_left' rfl, List.take_left' rfl]

theorem take_app (A R : List Bool) (l : ℕ) (hl : A.length = l) : (A ++ R).take l = A :=
  List.take_left' hl

section Pure
variable (A1 A2 A3 A4 A5 A6 A7 A8 R : List Bool) (o l : ℕ)

theorem slice2 (ho : A1.length = o) (hl : A2.length = l) : slice o l (A1 ++ (A2 ++ R)) = A2 :=
  slice_app _ _ _ _ _ ho hl

theorem slice4 (ho : A1.length + (A2.length + A3.length) = o) (hl : A4.length = l) :
    slice o l (A1 ++ (A2 ++ (A3 ++ (A4 ++ R)))) = A4 := by
  rw [show A1 ++ (A2 ++ (A3 ++ (A4 ++ R))) = (A1 ++ A2 ++ A3) ++ (A4 ++ R) by
    simp only [List.append_assoc]]
  exact slice_app _ _ _ _ _ (by simp only [List.length_append]; omega) hl

theorem slice5 (ho : A1.length + (A2.length + (A3.length + A4.length)) = o) (hl : A5.length = l) :
    slice o l (A1 ++ (A2 ++ (A3 ++ (A4 ++ (A5 ++ R))))) = A5 := by
  rw [show A1 ++ (A2 ++ (A3 ++ (A4 ++ (A5 ++ R)))) = (A1 ++ A2 ++ A3 ++ A4) ++ (A5 ++ R) by
    simp only [List.append_assoc]]
  exact slice_app _ _ _ _ _ (by simp only [List.length_append]; omega) hl

theorem slice6 (ho : A1.length + (A2.length + (A3.length + A4.length)) + A5.length = o)
    (hl : A6.length = l) :
    slice o l (A1 ++ (A2 ++ (A3 ++ (A4 ++ (A5 ++ (A6 ++ R)))))) = A6 := by
  rw [show A1 ++ (A2 ++ (A3 ++ (A4 ++ (A5 ++ (A6 ++ R))))) =
      (A1 ++ A2 ++ A3 ++ A4 ++ A5) ++ (A6 ++ R) by simp only [List.append_assoc]]
  exact slice_app _ _ _ _ _ (by simp only [List.length_append]; omega) hl

theorem slice7 (ho : A1.length + (A2.length + (A3.length + A4.length)) + A5.length + A6.length = o)
    (hl : A7.length = l) :
    slice o l (A1 ++ (A2 ++ (A3 ++ (A4 ++ (A5 ++ (A6 ++ (A7 ++ R))))))) = A7 := by
  rw [show A1 ++ (A2 ++ (A3 ++ (A4 ++ (A5 ++ (A6 ++ (A7 ++ R)))))) =
      (A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6) ++ (A7 ++ R) by simp only [List.append_assoc]]
  exact slice_app _ _ _ _ _ (by simp only [List.length_append]; omega) hl

theorem slice8 (ho : A1.length + (A2.length + (A3.length + A4.length)) + A5.length + A6.length +
      A7.length = o) (hl : A8.length = l) :
    slice o l (A1 ++ (A2 ++ (A3 ++ (A4 ++ (A5 ++ (A6 ++ (A7 ++ A8))))))) = A8 := by
  rw [show A1 ++ (A2 ++ (A3 ++ (A4 ++ (A5 ++ (A6 ++ (A7 ++ A8)))))) =
      (A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7) ++ (A8 ++ []) by simp only [List.append_assoc,
        List.append_nil]]
  exact slice_app _ _ _ _ _ (by simp only [List.length_append]; omega) hl

end Pure

variable {Sid : Type} [Global.Session Sid]

/-- The width of the local seed. -/
abbrev seedW (k Q : ℕ) : ℕ := (seedCode k (degree k Q)).width
/-- The offset of the foreign seed. -/
abbrev forOff (k Q : ℕ) : ℕ := seedW k Q + ((columnsCode k).width + (coinsCode k).width)

section
variable (Sid)

/-- The offset of the receiver coins. -/
abbrev recvOff (k Q : ℕ) : ℕ := sendOff Sid k Q + (senderCode k).width
/-- The offset of the first packet. -/
abbrev firstOff (k Q : ℕ) : ℕ := recvOff Sid k Q + (receiverCode k).width
/-- The offset of the masks. -/
abbrev maskOff (k Q : ℕ) : ℕ := firstOff Sid k Q + (Wire.first k).width

end

theorem seed_slice (k Q : ℕ) (t : SenderTape Sid k Q) :
    (tapeWord Sid k Q t).take (seedW k Q) = word (seedCode k (degree k Q)) t.seed := by
  rw [tapeWord_eq]
  exact take_app _ _ _ (length_word _ _)

theorem columns_slice (k Q : ℕ) (t : SenderTape Sid k Q) :
    slice (seedW k Q) (columnsCode k).width (tapeWord Sid k Q t) =
      word (columnsCode k) t.columns := by
  rw [tapeWord_eq]
  exact slice2 _ _ _ _ _ (length_word _ _) (length_word _ _)

theorem foreign_slice (k Q : ℕ) (t : SenderTape Sid k Q) :
    slice (forOff k Q) (foreignSeedCode Sid k (2 * Q)).width (tapeWord Sid k Q t) =
      word (foreignSeedCode Sid k (2 * Q)) t.foreign := by
  rw [tapeWord_eq]
  exact slice4 _ _ _ _ _ _ _ (by simp only [length_word]) (length_word _ _)

theorem sender_slice (k Q : ℕ) (t : SenderTape Sid k Q) :
    slice (sendOff Sid k Q) (senderCode k).width (tapeWord Sid k Q t) =
      word (senderCode k) t.sender := by
  rw [tapeWord_eq]
  exact slice5 _ _ _ _ _ _ _ _ (by simp only [length_word]) (length_word _ _)

theorem receiver_slice (k Q : ℕ) (t : SenderTape Sid k Q) :
    slice (recvOff Sid k Q) (receiverCode k).width (tapeWord Sid k Q t) =
      word (receiverCode k) t.receiver := by
  rw [tapeWord_eq]
  exact slice6 _ _ _ _ _ _ _ _ _ (by simp only [length_word]) (length_word _ _)

theorem first_slice (k Q : ℕ) (t : SenderTape Sid k Q) :
    slice (firstOff Sid k Q) (Wire.first k).width (tapeWord Sid k Q t) =
      word (Wire.first k) t.first := by
  rw [tapeWord_eq]
  exact slice7 _ _ _ _ _ _ _ _ _ _ (by simp only [length_word]) (length_word _ _)

theorem masks_slice (k Q : ℕ) (t : SenderTape Sid k Q) :
    slice (maskOff Sid k Q) (masksCode k).width (tapeWord Sid k Q t) =
      word (masksCode k) t.masks := by
  rw [tapeWord_eq]
  exact slice8 _ _ _ _ _ _ _ _ _ _ (by simp only [length_word]) (length_word _ _)

/-- **The honest sender coins** from the tape's sender slice: the first bit of the label
difference removed. -/
theorem sender_live (k : ℕ) (s : (shape k).Sender) :
    (word (senderCode k) s).take (baseW k) ++ (word (senderCode k) s).drop (baseW k + 1) =
      word (State.sender k) s := by
  have hl : baseW k ≤ (word (State.sender k) s).length := by
    rw [length_word]
    change baseW k ≤ ((bitsCode (label k)).pi (rawRows k)).width + _
    exact Nat.le_add_right _ _
  have ht : ((word (State.sender k) s).take (baseW k)).length = baseW k := by
    rw [List.length_take]; omega
  rw [senderCode_word, List.take_left' ht, ← List.drop_drop, List.drop_left' ht]
  simp

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
