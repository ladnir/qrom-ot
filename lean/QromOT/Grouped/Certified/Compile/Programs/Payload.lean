import QromOT.Grouped.Certified.Compile.Programs.PayloadAux.Finish

/-! # X1p4: the compiled payload and finish (`payload`, `finish`)

For every fetcher `F` with the canonical gather orders `hF : F.Orders`, every polynomial-time
parameter `κ`, and arguments with polynomial-time code words:

* `Compiled.payload`: the sender's round-4 payload `Reads.payload s M δ u`; output code
  `flight6 (batch k) (Wire.fields k)`. Statement: `audit/a3/Gather.lean` (X1p4), unchanged.
  It holds for every fetcher with the orders, in particular `tableFetch` (with its orders).
* `Compiled.finish`: the receiver's output `Reads.finish r σ x Y`; output code
  `output (batch k) (Wire.fields k)`. The labels `x` have the code of the `check` result,
  `(bitsCode (label k)).pi (rawRows k)`.

Both are the gather of the `.output` masks (`PayloadAux.masks` by `Compiled.gather₂`,
`PayloadAux.finishMasks` by `Compiled.gather`) followed by a word map (`PayloadAux.payload_word`,
`PayloadAux.outWord_exact`). `NoSample.payload`, `NoSample.finish`: both draw no coins.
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
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (choice flight5 flight6 pairs output)
open FS.Growing FourWay
open FourWay.LinearWord (addWord addWord_ppt)

/-- **The payload draws no coins.** -/
theorem NoSample.payload {k : ℕ} (s : (shape k).Sender) (M : (batch k).Pairs) (δ : (batch k).L)
    (u : Correction (batch k)) : NoSample (Reads.payload s M δ u) :=
  (NoSample.gather _ fun _ => NoSample.gather _ fun _ => NoSample.fetch _ _ _).bind fun _ =>
    NoSample.pure _

/-- **The finish draws no coins.** -/
theorem NoSample.finish {k : ℕ} (r : (shape k).Receiver) (σ : (batch k).Choice)
    (x : (batch k).Row → (batch k).L) (Y : Payload (batch k)) :
    NoSample (Reads.finish r σ x Y) :=
  (NoSample.gather _ fun _ => NoSample.fetch _ _ _).bind fun _ => NoSample.pure _

section Programs
open FourWay.State (receiver sender)
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)

local notation "fstB" => ComputableInPolyTime.fst i encBits
local notation "sndB" => ComputableInPolyTime.snd i encBits

/-- **X1p4: the sender payload, compiled.** -/
def Compiled.payload (s : (a : α) → (shape (κ a)).Sender)
    (hs : ComputableInPolyTime (fun a => word (sender (κ a)) (s a)) i encBits)
    (M : (a : α) → (batch (κ a)).Pairs)
    (hM : ComputableInPolyTime (fun a => word (QromOT.BatchOT.Global.CertifiedNetworkCodecs.pairs
      (batch (κ a)) (Wire.fields (κ a))) (M a)) i encBits)
    (δ : (a : α) → (batch (κ a)).L)
    (hδ : ComputableInPolyTime (fun a => word (bitsCode (label (κ a))) (δ a)) i encBits)
    (u : (a : α) → Correction (batch (κ a)))
    (hu : ComputableInPolyTime (fun a => word (QromOT.BatchOT.Global.CertifiedNetworkCodecs.flight5
      (batch (κ a)) (Wire.fields (κ a))) (u a)) i encBits) :
    Compiled F (fun a => QromOT.BatchOT.Global.CertifiedNetworkCodecs.flight6
        (batch (κ a)) (Wire.fields (κ a)))
      (fun a => Reads.payload (s a) (M a) (δ a) (u a)) :=
  Compiled.ofEq F
    (Compiled.map F (PayloadAux.masks F hF hκ s hs δ hδ u hu)
      (fun a t => ((s a).finalSalt, fun j b => M a j b + t j b))
      (fun y => word (bitsCode (n (κ y.1))) (s y.1).finalSalt ++
        addWord (word (pairs (batch (κ y.1)) (Wire.fields (κ y.1))) (M y.1)) y.2)
      (ComputableInPolyTime.bitsAppend
        ((StartAux.slot_ppt State.sndSlotFinalSalt hκ hs).comp fstB)
        (addWord_ppt (hM.comp fstB) sndB))
      (fun a t => PayloadAux.payload_word (κ a) (s a) (M a) t))
    (fun a => (bind_pure_comp (fun t : Fin (batch (κ a)).n → ZMod 2 → (shape (κ a)).Answer .output =>
        ((s a).finalSalt, fun j b => M a j b + t j b)) _).symm.trans
      (PayloadAux.payload_eq (κ a) (s a) (M a) (δ a) (u a)).symm)

/-- **X1p4: the receiver finish, compiled.** The labels `x` have the code of the `check`
result. -/
def Compiled.finish (r : (a : α) → (shape (κ a)).Receiver)
    (hr : ComputableInPolyTime (fun a => word (receiver (κ a)) (r a)) i encBits)
    (σ : (a : α) → (batch (κ a)).Choice)
    (hσ : ComputableInPolyTime (fun a => word (QromOT.BatchOT.Global.CertifiedNetworkCodecs.choice
      (batch (κ a))) (σ a)) i encBits)
    (x : (a : α) → (batch (κ a)).Row → (batch (κ a)).L)
    (hx : ComputableInPolyTime (fun a => word ((bitsCode (label (κ a))).pi (rawRows (κ a))) (x a))
      i encBits)
    (Y : (a : α) → Payload (batch (κ a)))
    (hY : ComputableInPolyTime (fun a => word (QromOT.BatchOT.Global.CertifiedNetworkCodecs.flight6
      (batch (κ a)) (Wire.fields (κ a))) (Y a)) i encBits) :
    Compiled F (fun a => QromOT.BatchOT.Global.CertifiedNetworkCodecs.output
        (batch (κ a)) (Wire.fields (κ a)))
      (fun a => Reads.finish (r a) (σ a) (x a) (Y a)) :=
  Compiled.ofEq F
    (Compiled.map F (PayloadAux.finishMasks F hF hκ r hr σ hσ x hx Y hY)
      (fun a t => fun j => (Y a).2 j (σ a j) + t j)
      (fun y => PayloadAux.outWord (κ y.1) (word (choice (batch (κ y.1))) (σ y.1))
        (word (pairs (batch (κ y.1)) (Wire.fields (κ y.1))) (Y y.1).2) y.2)
      (PayloadAux.outWord_ppt (hκ.comp fstB) (hσ.comp fstB)
        ((PayloadAux.f6Snd_ppt hκ Y hY).comp fstB) sndB)
      (fun a t => (congrArg (PayloadAux.outWord (κ a) (word (choice (batch (κ a))) (σ a))
          (word (pairs (batch (κ a)) (Wire.fields (κ a))) (Y a).2))
          (StartAux.word_finEnum (answerCode (κ a) .output) (n (κ a)) t)).trans
        (PayloadAux.outWord_exact (κ a) (σ a) (Y a).2 t)))
    (fun a => (bind_pure_comp (fun t : Fin (batch (κ a)).n → (shape (κ a)).Answer .output =>
        fun j => (Y a).2 j (σ a j) + t j) _).symm.trans
      (PayloadAux.finish_eq (κ a) (r a) (σ a) (x a) (Y a)).symm)

end Programs

end QromOT.BatchOT.Grouped.Lattice.Certified
