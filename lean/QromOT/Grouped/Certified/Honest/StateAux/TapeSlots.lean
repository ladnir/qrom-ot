import QromOT.Grouped.Certified.Honest.StateAux.Tapes

/-! # X2s: field slots of the receiver and sender tapes

One `Slot` per structure field, with the structure projection as getter and the structure
update as setter (both by `rfl` from the tuple slots).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.State
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Grouped.Layout (Digit)
open FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform CertifiedFixedCodec

/-! ## Receiver -/

section Receiver
open Slot

private abbrev R4 (k : ℕ) := (rcvPad k).prod (rcvMatrix k)
private abbrev R3 (k : ℕ) := (rcvPad k).prod (R4 k)
private abbrev R2 (k : ℕ) := (rcvKey k).prod (R3 k)

private theorem wR4 : HasWidth R4 := (uniform_rcvPad.prod uniform_rcvMatrix).width
private theorem wR3 : HasWidth R3 := width_prod uniform_rcvPad.width wR4
private theorem wR2 : HasWidth R2 := width_prod uniform_rcvKey.width wR3

private def tR2 := snd rcvChoice R2 uniform_rcvChoice.width wR2
private def tR3 := tR2.comp (snd rcvKey R3 uniform_rcvKey.width wR3)
private def tR4 := tR3.comp (snd rcvPad R4 uniform_rcvPad.width wR4)

def rcvSlotChoice : Slot receiver (fun k => Fin (n k) → Digit) :=
  ((fst rcvChoice R2 uniform_rcvChoice.width).transfer receiverEquiv).congr
    (fun _ r => r.choice) (fun _ r v => {r with choice := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def rcvSlotKey : Slot receiver (fun k => Fin (n k) → Bits (kcSize k)) :=
  ((tR2.comp (fst rcvKey R3 uniform_rcvKey.width)).transfer receiverEquiv).congr
    (fun _ r => r.key) (fun _ r v => {r with key := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def rcvSlotZ : Slot receiver (fun k => Fin (n k) → Bits (n k * 2)) :=
  ((tR3.comp (fst rcvPad R4 uniform_rcvPad.width)).transfer receiverEquiv).congr
    (fun _ r => r.z) (fun _ r v => {r with z := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def rcvSlotL : Slot receiver (fun k => Fin (n k) → Bits (n k * 2)) :=
  ((tR4.comp (fst rcvPad rcvMatrix uniform_rcvPad.width)).transfer receiverEquiv).congr
    (fun _ r => r.l) (fun _ r v => {r with l := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def rcvSlotMatrix : Slot receiver (fun k => (batch k).OutSeed) :=
  ((tR4.comp (snd rcvPad rcvMatrix uniform_rcvPad.width uniform_rcvMatrix.width)).transfer
    receiverEquiv).congr
    (fun _ r => r.matrix) (fun _ r v => {r with matrix := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

end Receiver

/-! ## Sender -/

section Sender
open Slot

private abbrev S6 (k : ℕ) := (sndRandomness k).prod (sndFinalSalt k)
private abbrev S5 (k : ℕ) := (sndCoins k).prod (S6 k)
private abbrev S4 (k : ℕ) := (sndOffsets k).prod (S5 k)
private abbrev S3 (k : ℕ) := (sndSalt k).prod (S4 k)
private abbrev S2 (k : ℕ) := (odd k).prod (S3 k)

private theorem wS6 : HasWidth S6 := (uniform_sndRandomness.prod uniform_sndFinalSalt).width
private theorem wS5 : HasWidth S5 := width_prod uniform_sndCoins.width wS6
private theorem wS4 : HasWidth S4 := width_prod uniform_sndOffsets.width wS5
private theorem wS3 : HasWidth S3 := width_prod uniform_sndSalt.width wS4
private theorem wS2 : HasWidth S2 := width_prod uniform_odd.width wS3

private def tS2 := snd sndBase S2 uniform_sndBase.width wS2
private def tS3 := tS2.comp (snd odd S3 uniform_odd.width wS3)
private def tS4 := tS3.comp (snd sndSalt S4 uniform_sndSalt.width wS4)
private def tS5 := tS4.comp (snd sndOffsets S5 uniform_sndOffsets.width wS5)
private def tS6 := tS5.comp (snd sndCoins S6 uniform_sndCoins.width wS6)

def sndSlotBase : Slot sender (fun k => Fin (rawRows k) → Bits (label k)) :=
  ((fst sndBase S2 uniform_sndBase.width).transfer senderEquiv).congr
    (fun _ s => s.base) (fun _ s v => {s with base := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def sndSlotDifference : Slot sender (fun k => {δ : (batch k).L // (batch k).π δ = 1}) :=
  ((tS2.comp (fst odd S3 uniform_odd.width)).transfer senderEquiv).congr
    (fun _ s => s.difference) (fun _ s v => {s with difference := v})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

def sndSlotSalt : Slot sender (fun k => Bits (2 * k)) :=
  ((tS3.comp (fst sndSalt S4 uniform_sndSalt.width)).transfer senderEquiv).congr
    (fun _ s => s.salt) (fun _ s v => {s with salt := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def sndSlotOffsets : Slot sender (fun _ => ZMod 2 → Bits 0) :=
  ((tS4.comp (fst sndOffsets S5 uniform_sndOffsets.width)).transfer senderEquiv).congr
    (fun _ s => s.offsets) (fun _ s v => {s with offsets := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def sndSlotCoins : Slot sender (fun k => Fin (n k) → ZMod 2 → Bits (ecSize k)) :=
  ((tS5.comp (fst sndCoins S6 uniform_sndCoins.width)).transfer senderEquiv).congr
    (fun _ s => s.coins) (fun _ s v => {s with coins := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def sndSlotRandomness : Slot sender (fun k => Fin (n k) → Digit → Bits (label k)) :=
  ((tS6.comp (fst sndRandomness sndFinalSalt uniform_sndRandomness.width)).transfer
    senderEquiv).congr
    (fun _ s => s.randomness) (fun _ s v => {s with randomness := v})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

def sndSlotFinalSalt : Slot sender (fun k => Bits (n k)) :=
  ((tS6.comp (snd sndRandomness sndFinalSalt uniform_sndRandomness.width
    uniform_sndFinalSalt.width)).transfer senderEquiv).congr
    (fun _ s => s.finalSalt) (fun _ s v => {s with finalSalt := v})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

end Sender

end QromOT.BatchOT.Grouped.Lattice.FourWay.State
