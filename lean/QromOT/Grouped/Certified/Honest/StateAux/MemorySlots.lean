import QromOT.Grouped.Certified.Honest.StateAux.Memory

/-! # X2s: the party slots of the memory code

One `Slot memoryCode` per memory field (`mem*`), with the structure projection as getter and
the structure update as setter. The tape fields are reached through `memR` and `memS`
(`memR*`, `memS*`), for example `memRKey.get k m = m.r.key`. Every slot offset is polynomial
time in `k` (`Slot.off_ppt`) and every read and update is a polynomial-time word program
(`Slot.slice_ppt`, `Slot.put_ppt`, `Slot.read_ppt`, `Slot.write_ppt`) that is exact on memory
words (`Slot.slice_word`, `Slot.put_word`).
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
open Slot

private abbrev M9 (k : ℕ) := (memMail k).prod (memMail k)
private abbrev M8 (k : ℕ) := (memSent k).prod (M9 k)
private abbrev M7 (k : ℕ) := (memDelta k).prod (M8 k)
private abbrev M6 (k : ℕ) := (phase k).prod (M7 k)
private abbrev M5 (k : ℕ) := (memPairs k).prod (M6 k)
private abbrev M4 (k : ℕ) := (memChoice k).prod (M5 k)
private abbrev M3 (k : ℕ) := (sender k).prod (M4 k)

private theorem wM9 : HasWidth M9 := (uniform_memMail.prod uniform_memMail).width
private theorem wM8 : HasWidth M8 := width_prod uniform_memSent.width wM9
private theorem wM7 : HasWidth M7 := width_prod uniform_memDelta.width wM8
private theorem wM6 : HasWidth M6 := width_prod uniform_phase.width wM7
private theorem wM5 : HasWidth M5 := width_prod uniform_memPairs.width wM6
private theorem wM4 : HasWidth M4 := width_prod uniform_memChoice.width wM5
private theorem wM3 : HasWidth M3 := width_prod uniform_sender.width wM4

private def t3 := snd receiver M3 uniform_receiver.width wM3
private def t4 := t3.comp (snd sender M4 uniform_sender.width wM4)
private def t5 := t4.comp (snd memChoice M5 uniform_memChoice.width wM5)
private def t6 := t5.comp (snd memPairs M6 uniform_memPairs.width wM6)
private def t7 := t6.comp (snd phase M7 uniform_phase.width wM7)
private def t8 := t7.comp (snd memDelta M8 uniform_memDelta.width wM8)
private def t9 := t8.comp (snd memSent M9 uniform_memSent.width wM9)

/-! ## The nine memory fields -/

def memR : Slot memoryCode (fun k => (shape k).Receiver) :=
  ((fst receiver M3 uniform_receiver.width).transfer memoryEquiv).congr
    (fun _ m => m.r) (fun _ m v => {m with r := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memS : Slot memoryCode (fun k => (shape k).Sender) :=
  ((t3.comp (fst sender M4 uniform_sender.width)).transfer memoryEquiv).congr
    (fun _ m => m.s) (fun _ m v => {m with s := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memChoiceSlot : Slot memoryCode (fun k => Option (batch k).Choice) :=
  ((t4.comp (fst memChoice M5 uniform_memChoice.width)).transfer memoryEquiv).congr
    (fun _ m => m.choice) (fun _ m v => {m with choice := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memPairsSlot : Slot memoryCode (fun k => Option (batch k).Pairs) :=
  ((t5.comp (fst memPairs M6 uniform_memPairs.width)).transfer memoryEquiv).congr
    (fun _ m => m.pairs) (fun _ m v => {m with pairs := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memPhase : Slot memoryCode (fun k => Phase (batch k)) :=
  ((t6.comp (fst phase M7 uniform_phase.width)).transfer memoryEquiv).congr
    (fun _ m => m.phase) (fun _ m v => {m with phase := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memDeltaSlot : Slot memoryCode (fun k => Option (batch k).L) :=
  ((t7.comp (fst memDelta M8 uniform_memDelta.width)).transfer memoryEquiv).congr
    (fun _ m => m.delta) (fun _ m v => {m with delta := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memSentSlot : Slot memoryCode (fun _ => Bool) :=
  ((t8.comp (fst memSent M9 uniform_memSent.width)).transfer memoryEquiv).congr
    (fun _ m => m.sent) (fun _ m v => {m with sent := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memFromSender : Slot memoryCode (fun k => Option (shape k).Message) :=
  ((t9.comp (fst memMail memMail uniform_memMail.width)).transfer memoryEquiv).congr
    (fun _ m => m.fromSender) (fun _ m v => {m with fromSender := v})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

def memFromReceiver : Slot memoryCode (fun k => Option (shape k).Message) :=
  ((t9.comp (snd memMail memMail uniform_memMail.width uniform_memMail.width)).transfer
    memoryEquiv).congr
    (fun _ m => m.fromReceiver) (fun _ m v => {m with fromReceiver := v})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

/-! ## Tape fields inside the memory -/

def memRChoice : Slot memoryCode (fun k => Fin (n k) → Digit) :=
  (memR.comp rcvSlotChoice).congr (fun _ m => m.r.choice)
    (fun _ m v => {m with r := {m.r with choice := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memRKey : Slot memoryCode (fun k => Fin (n k) → Bits (kcSize k)) :=
  (memR.comp rcvSlotKey).congr (fun _ m => m.r.key)
    (fun _ m v => {m with r := {m.r with key := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memRZ : Slot memoryCode (fun k => Fin (n k) → Bits (n k * 2)) :=
  (memR.comp rcvSlotZ).congr (fun _ m => m.r.z)
    (fun _ m v => {m with r := {m.r with z := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memRL : Slot memoryCode (fun k => Fin (n k) → Bits (n k * 2)) :=
  (memR.comp rcvSlotL).congr (fun _ m => m.r.l)
    (fun _ m v => {m with r := {m.r with l := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memRMatrix : Slot memoryCode (fun k => (batch k).OutSeed) :=
  (memR.comp rcvSlotMatrix).congr (fun _ m => m.r.matrix)
    (fun _ m v => {m with r := {m.r with matrix := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memSBase : Slot memoryCode (fun k => Fin (rawRows k) → Bits (label k)) :=
  (memS.comp sndSlotBase).congr (fun _ m => m.s.base)
    (fun _ m v => {m with s := {m.s with base := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memSDifference : Slot memoryCode (fun k => {δ : (batch k).L // (batch k).π δ = 1}) :=
  (memS.comp sndSlotDifference).congr (fun _ m => m.s.difference)
    (fun _ m v => {m with s := {m.s with difference := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memSSalt : Slot memoryCode (fun k => Bits (2 * k)) :=
  (memS.comp sndSlotSalt).congr (fun _ m => m.s.salt)
    (fun _ m v => {m with s := {m.s with salt := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memSOffsets : Slot memoryCode (fun _ => ZMod 2 → Bits 0) :=
  (memS.comp sndSlotOffsets).congr (fun _ m => m.s.offsets)
    (fun _ m v => {m with s := {m.s with offsets := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memSCoins : Slot memoryCode (fun k => Fin (n k) → ZMod 2 → Bits (ecSize k)) :=
  (memS.comp sndSlotCoins).congr (fun _ m => m.s.coins)
    (fun _ m v => {m with s := {m.s with coins := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memSRandomness : Slot memoryCode (fun k => Fin (n k) → Digit → Bits (label k)) :=
  (memS.comp sndSlotRandomness).congr (fun _ m => m.s.randomness)
    (fun _ m v => {m with s := {m.s with randomness := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def memSFinalSalt : Slot memoryCode (fun k => Bits (n k)) :=
  (memS.comp sndSlotFinalSalt).congr (fun _ m => m.s.finalSalt)
    (fun _ m v => {m with s := {m.s with finalSalt := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

end QromOT.BatchOT.Grouped.Lattice.FourWay.State
