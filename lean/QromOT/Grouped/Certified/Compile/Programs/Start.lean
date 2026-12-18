import QromOT.Grouped.Certified.Compile.Programs.StartAux.Group

/-! # X1p1: the compiled receiver start (`firstGroup`, `start`)

For every fetcher `F` with the canonical gather orders `hF : F.Orders`, every polynomial-time
parameter `κ`, and every receiver tape with a polynomial-time code word:

* `Compiled.firstGroup`: the packet of one group, `Reads.firstGroup r g`, for a group `g` given
  by a polynomial-time `groupCode` word; output code `Wire.packet k`. It needs no order.
* `Compiled.start`: `Reads.start r` (the gather of the packets over `G = Fin (n k)`, then the
  `.first` digest); output code `(Wire.first k).prod (bvCode wb)`.

The gather is `Compiled.gather` with the order `finEnum (n k)` (`hF.fin`); its body is
`Compiled.firstGroup` over the index extended by the unary position, at the clamped group
`StartAux.groupAt`. The gathered word is the word of `Wire.first k` (`StartAux.word_finEnum`).
The receiver fields of a group are read from the tape word by the slots `State.rcvSlot*` and
the group block (`StartAux.fieldAt`).

`NoSample.firstGroup`, `NoSample.start`: both programs draw no coins.

Statement of `Compiled.start`: `audit/a3/Gather.lean` (X1p1), unchanged.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod)
open FS.Growing FourWay

/-- **The packet of a group draws no coins.** -/
theorem NoSample.firstGroup {k : ℕ} (r : (shape k).Receiver) (g : (shape k).G) :
    NoSample (Reads.firstGroup r g) := by
  rw [StartAux.firstGroup_eq]
  exact (NoSample.fetch _ _ _).bind fun _ => (NoSample.fetch _ _ _).bind fun _ =>
    (NoSample.fetch _ _ _).bind fun _ => NoSample.pure _

/-- **The receiver start draws no coins.** -/
theorem NoSample.start {k : ℕ} (r : (shape k).Receiver) : NoSample (Reads.start r) :=
  (NoSample.gather _ fun g => NoSample.firstGroup r g).bind fun _ =>
    (NoSample.fetch _ _ _).bind fun _ => NoSample.pure _

namespace StartAux

/-! ### The receiver fields of a group -/

section Fields
variable {β : Type} {e : β ↪ List Bool} {κ : β → ℕ} (hκ : ComputableInPolyTime κ e encUnary)
  (r : (b : β) → (shape (κ b)).Receiver)
  (hr : ComputableInPolyTime (fun b => word (State.receiver (κ b)) (r b)) e encBits)
  (g : (b : β) → (shape (κ b)).G)
  (hg : ComputableInPolyTime (fun b => word (groupCode (κ b)) (g b)) e encBits)
include hκ hr hg

theorem choiceAt_ppt :
    ComputableInPolyTime (fun b => word digitCode ((r b).choice (g b))) e encBits :=
  (fieldAt_ppt hκ (ComputableInPolyTime.const digitCode.width)
    (slot_ppt State.rcvSlotChoice hκ hr) hg).of_enc_eq fun b =>
      congrArg encBits (fieldAt_exact digitCode (κ b) (r b).choice (g b)).symm

theorem keyAt_ppt :
    ComputableInPolyTime (fun b => word (bitsCode (kcSize (κ b))) ((r b).key (g b))) e encBits :=
  (fieldAt_ppt hκ ((bitsW kcSize_ppt).comp hκ) (slot_ppt State.rcvSlotKey hκ hr) hg).of_enc_eq
    fun b => congrArg encBits (fieldAt_exact (bitsCode (kcSize (κ b))) (κ b) (r b).key (g b)).symm

theorem zAt_ppt :
    ComputableInPolyTime (fun b => word (bitsCode (n (κ b) * 2)) ((r b).z (g b))) e encBits :=
  (fieldAt_ppt hκ ((bitsW padSize_ppt).comp hκ) (slot_ppt State.rcvSlotZ hκ hr) hg).of_enc_eq
    fun b => congrArg encBits (fieldAt_exact (bitsCode (n (κ b) * 2)) (κ b) (r b).z (g b)).symm

theorem lAt_ppt :
    ComputableInPolyTime (fun b => word (bitsCode (n (κ b) * 2)) ((r b).l (g b))) e encBits :=
  (fieldAt_ppt hκ ((bitsW padSize_ppt).comp hκ) (slot_ppt State.rcvSlotL hκ hr) hg).of_enc_eq
    fun b => congrArg encBits (fieldAt_exact (bitsCode (n (κ b) * 2)) (κ b) (r b).l (g b)).symm

end Fields

end StartAux

section Programs
open FourWay.State (receiver)
variable {Op : Type} [DecidableEq Op]

/-- **X1p1: the packet of one group, compiled**, for any fetcher (no order needed), for a
receiver tape and a group given by polynomial-time words. -/
def Compiled.firstGroup {β : Type} {e : β ↪ List Bool} {κ : β → ℕ} (F : Fetcher Op e κ)
    (hκ : ComputableInPolyTime κ e encUnary) (r : (b : β) → (shape (κ b)).Receiver)
    (hr : ComputableInPolyTime (fun b => word (receiver (κ b)) (r b)) e encBits)
    (g : (b : β) → (shape (κ b)).G)
    (hg : ComputableInPolyTime (fun b => word (groupCode (κ b)) (g b)) e encBits) :
    Compiled F (fun b => Wire.packet (κ b)) (fun b => Reads.firstGroup (r b) (g b)) :=
  Compiled.ofEq F
    (StartAux.stageMatrix F hκ g hg (fun b => (r b).choice (g b))
      (StartAux.choiceAt_ppt hκ r hr g hg) (fun b => (r b).l (g b))
      (StartAux.lAt_ppt hκ r hr g hg) (fun b => (r b).z (g b)) (StartAux.zAt_ppt hκ r hr g hg)
      (fun b => (r b).key (g b)) (StartAux.keyAt_ppt hκ r hr g hg))
    (fun b => (StartAux.firstGroup_eq (κ b) (r b) (g b)).symm)

variable {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)

local notation "fstU" => ComputableInPolyTime.fst i encUnary
local notation "fstB" => ComputableInPolyTime.fst i encBits

include hκ in
theorem StartAux.card_group_ppt :
    ComputableInPolyTime (fun a => Fintype.card (shape (κ a)).G) i encUnary :=
  (n_ppt.comp hκ).of_enc_eq fun a => congrArg encUnary (Fintype.card_fin (n (κ a)))

/-- **The gather of the packets**, compiled with the order `finEnum (n k)`; output code
`Wire.first k`. -/
def StartAux.gatherFirst (r : (a : α) → (shape (κ a)).Receiver)
    (hr : ComputableInPolyTime (fun a => word (receiver (κ a)) (r a)) i encBits) :
    Compiled F (fun a => Wire.first (κ a)) (fun a =>
      Reads.gather (shape (κ a)).enumG (Reads.firstGroup (r a))) :=
  StartAux.recode F
    (Compiled.gather F (ι := fun a => (shape (κ a)).G) (StartAux.card_group_ppt hκ)
      (fun a => finEnum (n (κ a))) (fun a => hF.fin (n (κ a)))
      (fun a => Wire.packet (κ a)) (Wire.width_packet.comp hκ)
      (fun a g => Reads.firstGroup (r a) g) (fun a g => NoSample.firstGroup (r a) g)
      (fun a j => Reads.firstGroup (r a) (StartAux.groupAt (κ a) j))
      (fun a j => congrArg (Reads.firstGroup (r a)) (StartAux.finEnum_symm_groupAt (κ a) j).symm)
      (Compiled.firstGroup (F.comap (encProd i encUnary) Prod.fst fstU) (hκ.comp fstU)
        (fun b => r b.1) (hr.comp fstU) (fun b => StartAux.groupAt (κ b.1) b.2)
        (StartAux.groupAt_ppt (hκ.comp fstU) (ComputableInPolyTime.snd i encUnary))))
    (fun a K => StartAux.word_finEnum (Wire.packet (κ a)) (n (κ a)) K)

/-- The `.first` digest after the packets. -/
abbrev StartAux.startRest (k : ℕ) (K : (shape k).First) :
    (shape k).Code ((shape k).First × BitVec (batch k).wb) :=
  Reads.fetch (shape k) .first K >>= fun d => pure (K, d)

theorem StartAux.start_eq (k : ℕ) (r : (shape k).Receiver) :
    Reads.start r = Reads.gather (shape k).enumG (Reads.firstGroup r) >>= StartAux.startRest k := rfl

/-- The `.first` digest and the output pair, compiled. -/
def StartAux.startTail {β : Type} {e : β ↪ List Bool} {κ : β → ℕ} (F : Fetcher Op e κ)
    (hκ : ComputableInPolyTime κ e encUnary) (K : (b : β) → (shape (κ b)).First)
    (hK : ComputableInPolyTime (fun b => word (Wire.first (κ b)) (K b)) e encBits) :
    Compiled F (fun b => (Wire.first (κ b)).prod (bvCode (batch (κ b)).wb))
      (fun b => StartAux.startRest (κ b) (K b)) :=
  Compiled.ofEq F
    (Compiled.map F (Compiled.fetch F hκ .first K hK) (fun b d => (K b, d))
      (fun x => word (Wire.first (κ x.1)) (K x.1) ++ x.2)
      (ComputableInPolyTime.bitsAppend (hK.comp (ComputableInPolyTime.fst e encBits))
        (ComputableInPolyTime.snd e encBits))
      (fun b d => (word_prod (Wire.first (κ b)) (bvCode (batch (κ b)).wb) (K b, d)).symm))
    (fun b => (bind_pure_comp (fun d => (K b, d)) _).symm)

/-- **X1p1: the receiver start, compiled.** -/
def Compiled.start (r : (a : α) → (shape (κ a)).Receiver)
    (hr : ComputableInPolyTime (fun a => word (receiver (κ a)) (r a)) i encBits) :
    Compiled F (fun a => (Wire.first (κ a)).prod (bvCode (batch (κ a)).wb))
      (fun a => Reads.start (r a)) :=
  Compiled.ofEq F
    (StartAux.bindFull F (StartAux.gatherFirst F hF hκ r hr) (fun a => Wire.full_first (κ a))
      (fun a K => StartAux.startRest (κ a) K)
      (StartAux.startTail (StartAux.ext F) (hκ.comp fstB)
        (fun b => StartAux.fullDec (Wire.first (κ b.1)) (Wire.full_first (κ b.1)) b.2)
        (StartAux.fullDec_ppt Wire.width_first Wire.full_first (hκ.comp fstB)
          (ComputableInPolyTime.snd i encBits))))
    (fun a => (StartAux.start_eq (κ a) (r a)).symm)

end Programs

end QromOT.BatchOT.Grouped.Lattice.Certified
