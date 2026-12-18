import QromOT.Grouped.Certified.Controller.StateAux.TapeSlots

/-! # X3s1: field slots of the simulator memory and the mailbox

One `State.Slot simMemoryCode` per memory field (`simTape`, `simStage`, `simFromSender`,
`simFromReceiver`), with the structure projection as getter and the structure update as setter.
The tape fields are reached through `simTape` (`simR`, `simS`, `simKeys`, `simK`, `simZ`,
`simH`, `simTags`, `simPads`, `simCorrection`; for example `simKeys.get k m = m.tape.keys`); the
party blocks also with X2s's honest codes (`simRecv`, `simSend`) and their fields
(`simRKey.get k m = m.tape.r.key`, `simSCoins.get k m = m.tape.s.coins`, ...).

The mailbox `Encoding.Mail` has the slots `mailFromSender`, `mailFromReceiver`.

Every offset is polynomial time in `k` (`Slot.off_ppt`); every read and update is a
polynomial-time word program (`Slot.slice_ppt`, `Slot.put_ppt`, `Slot.read_ppt`,
`Slot.write_ppt`) exact on canonical words (`Slot.slice_word`, `Slot.put_word`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.SimState
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Grouped.Layout (Digit)
open FS.Growing
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform CertifiedFixedCodec
open State (Slot memMail uniform_memMail rcvSlotChoice rcvSlotKey rcvSlotZ rcvSlotL
  rcvSlotMatrix sndSlotBase sndSlotDifference sndSlotSalt sndSlotOffsets sndSlotCoins
  sndSlotRandomness sndSlotFinalSalt)
open State.Slot

private abbrev Q4 (k : ℕ) := (memMail k).prod (memMail k)
private abbrev Q3 (k : ℕ) := (stage k).prod (Q4 k)

private theorem wQ4 : HasWidth Q4 := (uniform_memMail.prod uniform_memMail).width
private theorem wQ3 : HasWidth Q3 := width_prod width_stage wQ4

private def v3 := snd tape Q3 width_tape wQ3
private def v4 := v3.comp (snd stage Q4 width_stage wQ4)

/-! ## The four memory fields -/

def simTape : Slot simMemoryCode (fun k => Sim.Tape (shape k)) :=
  ((fst tape Q3 width_tape).transfer simEquiv).congr
    (fun _ m => m.tape) (fun _ m v => {m with tape := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def simStage : Slot simMemoryCode (fun k => Sim.Stage (shape k)) :=
  ((v3.comp (fst stage Q4 width_stage)).transfer simEquiv).congr
    (fun _ m => m.stage) (fun _ m v => {m with stage := v}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def simFromSender : Slot simMemoryCode (fun k => Option (shape k).Message) :=
  ((v4.comp (fst memMail memMail uniform_memMail.width)).transfer simEquiv).congr
    (fun _ m => m.fromSender) (fun _ m v => {m with fromSender := v})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

def simFromReceiver : Slot simMemoryCode (fun k => Option (shape k).Message) :=
  ((v4.comp (snd memMail memMail uniform_memMail.width uniform_memMail.width)).transfer
    simEquiv).congr
    (fun _ m => m.fromReceiver) (fun _ m v => {m with fromReceiver := v})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

/-! ## Tape fields inside the memory -/

def simR : Slot simMemoryCode (fun k => (shape k).Receiver) :=
  (simTape.comp tapeR).congr (fun _ m => m.tape.r)
    (fun _ m v => {m with tape := {m.tape with r := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def simS : Slot simMemoryCode (fun k => (shape k).Sender) :=
  (simTape.comp tapeS).congr (fun _ m => m.tape.s)
    (fun _ m v => {m with tape := {m.tape with s := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def simKeys : Slot simMemoryCode (fun k => (shape k).G → (shape k).A → (batch k).KeyCoins) :=
  (simTape.comp tapeKeys).congr (fun _ m => m.tape.keys)
    (fun _ m v => {m with tape := {m.tape with keys := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def simK : Slot simMemoryCode (fun k => (shape k).First) :=
  (simTape.comp tapeK).congr (fun _ m => m.tape.k)
    (fun _ m v => {m with tape := {m.tape with k := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def simZ : Slot simMemoryCode (fun k => (shape k).Masks) :=
  (simTape.comp tapeZ).congr (fun _ m => m.tape.z)
    (fun _ m v => {m with tape := {m.tape with z := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def simH : Slot simMemoryCode (fun k => BitVec (batch k).wb) :=
  (simTape.comp tapeH).congr (fun _ m => m.tape.h)
    (fun _ m v => {m with tape := {m.tape with h := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def simTags : Slot simMemoryCode (fun k => (batch k).Check → ZMod 2) :=
  (simTape.comp tapeTags).congr (fun _ m => m.tape.tags)
    (fun _ m v => {m with tape := {m.tape with tags := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def simPads : Slot simMemoryCode (fun k => Fin (batch k).n → (batch k).M) :=
  (simTape.comp tapePads).congr (fun _ m => m.tape.pads)
    (fun _ m v => {m with tape := {m.tape with pads := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def simCorrection : Slot simMemoryCode (fun k => (batch k).Choice) :=
  (simTape.comp tapeCorrection).congr (fun _ m => m.tape.correction)
    (fun _ m v => {m with tape := {m.tape with correction := v}})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

/-! ## Party blocks with the honest codes, and their fields -/

/-- The receiver block with field code `State.receiver`. -/
def simRecv : Slot simMemoryCode (fun k => (shape k).Receiver) :=
  (simTape.comp tapeRecv).congr (fun _ m => m.tape.r)
    (fun _ m v => {m with tape := {m.tape with r := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- The sender block with field code `State.sender`. -/
def simSend : Slot simMemoryCode (fun k => (shape k).Sender) :=
  (simTape.comp tapeSend).congr (fun _ m => m.tape.s)
    (fun _ m v => {m with tape := {m.tape with s := v}}) (fun _ _ => rfl) (fun _ _ _ => rfl)

def simRChoice : Slot simMemoryCode (fun k => Fin (n k) → Digit) :=
  (simRecv.comp rcvSlotChoice).congr (fun _ m => m.tape.r.choice)
    (fun _ m v => {m with tape := {m.tape with r := {m.tape.r with choice := v}}})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

def simRKey : Slot simMemoryCode (fun k => Fin (n k) → Bits (kcSize k)) :=
  (simRecv.comp rcvSlotKey).congr (fun _ m => m.tape.r.key)
    (fun _ m v => {m with tape := {m.tape with r := {m.tape.r with key := v}}})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

def simRZ : Slot simMemoryCode (fun k => Fin (n k) → Bits (n k * 2)) :=
  (simRecv.comp rcvSlotZ).congr (fun _ m => m.tape.r.z)
    (fun _ m v => {m with tape := {m.tape with r := {m.tape.r with z := v}}})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

def simRL : Slot simMemoryCode (fun k => Fin (n k) → Bits (n k * 2)) :=
  (simRecv.comp rcvSlotL).congr (fun _ m => m.tape.r.l)
    (fun _ m v => {m with tape := {m.tape with r := {m.tape.r with l := v}}})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

def simRMatrix : Slot simMemoryCode (fun k => (batch k).OutSeed) :=
  (simRecv.comp rcvSlotMatrix).congr (fun _ m => m.tape.r.matrix)
    (fun _ m v => {m with tape := {m.tape with r := {m.tape.r with matrix := v}}})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

def simSBase : Slot simMemoryCode (fun k => Fin (rawRows k) → Bits (label k)) :=
  (simSend.comp sndSlotBase).congr (fun _ m => m.tape.s.base)
    (fun _ m v => {m with tape := {m.tape with s := {m.tape.s with base := v}}})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

def simSDifference : Slot simMemoryCode (fun k => {δ : (batch k).L // (batch k).π δ = 1}) :=
  (simSend.comp sndSlotDifference).congr (fun _ m => m.tape.s.difference)
    (fun _ m v => {m with tape := {m.tape with s := {m.tape.s with difference := v}}})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

def simSSalt : Slot simMemoryCode (fun k => Bits (2 * k)) :=
  (simSend.comp sndSlotSalt).congr (fun _ m => m.tape.s.salt)
    (fun _ m v => {m with tape := {m.tape with s := {m.tape.s with salt := v}}})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

def simSOffsets : Slot simMemoryCode (fun _ => ZMod 2 → Bits 0) :=
  (simSend.comp sndSlotOffsets).congr (fun _ m => m.tape.s.offsets)
    (fun _ m v => {m with tape := {m.tape with s := {m.tape.s with offsets := v}}})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

def simSCoins : Slot simMemoryCode (fun k => Fin (n k) → ZMod 2 → Bits (ecSize k)) :=
  (simSend.comp sndSlotCoins).congr (fun _ m => m.tape.s.coins)
    (fun _ m v => {m with tape := {m.tape with s := {m.tape.s with coins := v}}})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

def simSRandomness : Slot simMemoryCode (fun k => Fin (n k) → Digit → Bits (label k)) :=
  (simSend.comp sndSlotRandomness).congr (fun _ m => m.tape.s.randomness)
    (fun _ m v => {m with tape := {m.tape with s := {m.tape.s with randomness := v}}})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

def simSFinalSalt : Slot simMemoryCode (fun k => Bits (n k)) :=
  (simSend.comp sndSlotFinalSalt).congr (fun _ m => m.tape.s.finalSalt)
    (fun _ m v => {m with tape := {m.tape with s := {m.tape.s with finalSalt := v}}})
    (fun _ _ => rfl) (fun _ _ _ => rfl)

/-! ## The mailbox -/

def mailFromSender : Slot mailCode (fun k => Option (shape k).Message) :=
  fst memMail memMail uniform_memMail.width

def mailFromReceiver : Slot mailCode (fun k => Option (shape k).Message) :=
  snd memMail memMail uniform_memMail.width uniform_memMail.width

@[simp] theorem mailFromSender_get (k : ℕ) (s : Encoding.Mail (shape k)) :
    mailFromSender.get k s = s.1 := rfl
@[simp] theorem mailFromReceiver_get (k : ℕ) (s : Encoding.Mail (shape k)) :
    mailFromReceiver.get k s = s.2 := rfl
@[simp] theorem mailFromSender_set (k : ℕ) (s : Encoding.Mail (shape k)) (v) :
    mailFromSender.set k s v = (v, s.2) := rfl
@[simp] theorem mailFromReceiver_set (k : ℕ) (s : Encoding.Mail (shape k)) (v) :
    mailFromReceiver.set k s v = (s.1, v) := rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay.SimState
