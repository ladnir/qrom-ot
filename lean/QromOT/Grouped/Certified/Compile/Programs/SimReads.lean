import QromOT.Grouped.Certified.Compile.Programs.SimReadsAux.Split
import QromOT.Grouped.Certified.Compile.Programs.SimReadsAux.Keys
import QromOT.Grouped.Certified.Compile.Programs.SimReadsAux.Unmask

/-! # X1s1: the simulator's public hash programs (`SimReads`), compiled

For every fetcher `F` with the canonical gather orders `hF : F.Orders`, every polynomial-time
parameter `κ`, and arguments with polynomial-time code words (the codes of the simulator tape
`Sample.tapeCode`, of the honest sender block `State.sender`, of the wire messages and of the
`deliver` stage):

* `Compiled.split`: `Reads.split s k h noise` (corrupt receiver, round 2), output code
  `Wire.response k`. Arguments: `s` in `State.sender k`, `k` in `Wire.first k`, `h` in
  `bvCode (batch k).wb`, `noise` in `bitsCode (count k)` (the tape field `tags`).
* `Compiled.selectedPayload`: `Reads.selectedPayload s u mask v` (corrupt receiver, round 4),
  output code `flight6 (batch k) (Wire.fields k)`. Arguments: `u` in `flight5`, `mask` in
  `gridCode (n k) (n k)` (the tape field `pads`), `v` in `output (batch k) (Wire.fields k)`.
* `Compiled.publicKeys`: `Reads.publicKeys K` (corrupt sender, start), output code
  `SimReadsAux.keysCode k`. Argument: `K` in `SimReadsAux.coinsCode k = Sample.branchGrid k
  (bitsCode (kcSize k))` (the tape field `keys`).
* `Compiled.unmask`: `Reads.unmask u x δ Y` (corrupt sender, delivery), output code
  `pairs (batch k) (Wire.fields k)`. Arguments: `x` in `SimState.deliverLabels k`, `δ` in
  `bitsCode (label k)` (the `deliver` stage payload `deliverCode`), `Y` in `flight6`.

`unmask` takes the extracted labels and difference as arguments: it does not compute
`extract`, so it needs no D0 (the value of `extract`/`inspect` is X1s2's). All gathers use
`hF.fin` only. Every program here draws no coins (`NoSample.split`, ...).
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
open FourWay.LinearWord (labelsCode addWord addWord_ppt)

/-! ### Coin-freeness -/

/-- **The split response draws no coins.** -/
theorem NoSample.split {k : ℕ} (s : (shape k).Sender) (f : (shape k).First)
    (h : BitVec (batch k).wb) (noise : (batch k).Check → ZMod 2) :
    NoSample (Reads.split s f h noise) :=
  (NoSample.fetch _ _ _).bind fun _ => (NoSample.fetch _ _ _).bind fun _ =>
    (NoSample.fetch _ _ _).bind fun _ => (NoSample.makeBody _ _ _).bind fun _ =>
      (NoSample.fetch _ _ _).bind fun _ =>
        (NoSample.gather _ fun _ => NoSample.fetch _ _ _).bind fun _ => NoSample.pure _

/-- **The selected payload draws no coins.** -/
theorem NoSample.selectedPayload {k : ℕ} (s : (shape k).Sender) (u : Correction (batch k))
    (mask : Hidden.Masks (batch k)) (v : (batch k).Output) :
    NoSample (Reads.selectedPayload s u mask v) :=
  (NoSample.gather _ fun _ => NoSample.fetch _ _ _).bind fun _ => NoSample.pure _

/-- **The public keys draw no coins.** -/
theorem NoSample.publicKeys {k : ℕ} (K : (shape k).G → (shape k).A → (batch k).KeyCoins) :
    NoSample (Reads.publicKeys (S := shape k) K) :=
  (NoSample.gather _ fun _ => NoSample.fetch _ _ _).bind fun _ => NoSample.pure _

/-- **The unmasking draws no coins.** -/
theorem NoSample.unmask {k : ℕ} (u : Correction (batch k))
    (x : (shape k).G × (shape k).I → (batch k).L) (δ : (batch k).L) (Y : Payload (batch k)) :
    NoSample (Reads.unmask (S := shape k) u x δ Y) :=
  (NoSample.gather _ fun _ => NoSample.gather _ fun _ => NoSample.fetch _ _ _).bind fun _ =>
    NoSample.pure _

section Programs
open FourWay.State (sender)
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)

/-- **X1s1: the split response, compiled.** -/
def Compiled.split (s : (a : α) → (shape (κ a)).Sender)
    (hs : ComputableInPolyTime (fun a => word (sender (κ a)) (s a)) i encBits)
    (k : (a : α) → (shape (κ a)).First)
    (hk : ComputableInPolyTime (fun a => word (Wire.first (κ a)) (k a)) i encBits)
    (h : (a : α) → BitVec (batch (κ a)).wb)
    (hh : ComputableInPolyTime (fun a => word (bvCode (batch (κ a)).wb) (h a)) i encBits)
    (noise : (a : α) → (batch (κ a)).Check → ZMod 2)
    (hnoise : ComputableInPolyTime (fun a => word (bitsCode (count (κ a))) (noise a)) i encBits) :
    Compiled F (fun a => Wire.response (κ a)) (fun a => Reads.split (s a) (k a) (h a) (noise a)) :=
  Compiled.ofEq F (SimReadsAux.stageFirst F hF hκ s hs k hk noise hnoise h hh)
    fun a => (SimReadsAux.split_eq (κ a) (s a) (k a) (h a) (noise a)).symm

/-- **X1s1: the selected payload, compiled.** -/
def Compiled.selectedPayload (s : (a : α) → (shape (κ a)).Sender)
    (hs : ComputableInPolyTime (fun a => word (sender (κ a)) (s a)) i encBits)
    (u : (a : α) → Correction (batch (κ a)))
    (hu : ComputableInPolyTime (fun a => word (flight5 (batch (κ a)) (Wire.fields (κ a))) (u a)) i
      encBits)
    (mask : (a : α) → Hidden.Masks (batch (κ a)))
    (hmask : ComputableInPolyTime (fun a => word (gridCode (n (κ a)) (n (κ a))) (mask a)) i encBits)
    (v : (a : α) → (batch (κ a)).Output)
    (hv : ComputableInPolyTime (fun a => word (output (batch (κ a)) (Wire.fields (κ a))) (v a)) i
      encBits) :
    Compiled F (fun a => flight6 (batch (κ a)) (Wire.fields (κ a)))
      (fun a => Reads.selectedPayload (s a) (u a) (mask a) (v a)) :=
  have hk₁ := hκ.comp (ComputableInPolyTime.fst i encBits)
  have hsalt₁ := (StartAux.slot_ppt State.sndSlotFinalSalt hκ hs).comp
    (ComputableInPolyTime.fst i encBits)
  have hbase₁ := (StartAux.slot_ppt State.sndSlotBase hκ hs).comp
    (ComputableInPolyTime.fst i encBits)
  have hu1₁ := (PayloadAux.corrFst_ppt hκ u hu).comp (ComputableInPolyTime.fst i encBits)
  have hu2₁ := (PayloadAux.corrSnd_ppt hκ u hu).comp (ComputableInPolyTime.fst i encBits)
  have hv₁ := hv.comp (ComputableInPolyTime.fst i encBits)
  have hm₁ := hmask.comp (ComputableInPolyTime.fst i encBits)
  Compiled.ofEq F
    (Compiled.map F (SimReadsAux.selHashes F hF hκ s hs u hu)
      (fun a t => ((s a).finalSalt,
        fun j b => if b = recover (s a) (u a) j then v a j + t j else mask a j))
      (fun y => word (bitsCode (n (κ y.1))) (s y.1).finalSalt ++
        SimReadsAux.selPairsWord (κ y.1) (word (gridCode (n (κ y.1)) (n (κ y.1))) (u y.1).1)
          (word (choice (batch (κ y.1))) (u y.1).2) (word (labelsCode (κ y.1)) (s y.1).base)
          (word (output (batch (κ y.1)) (Wire.fields (κ y.1))) (v y.1)) y.2
          (word (gridCode (n (κ y.1)) (n (κ y.1))) (mask y.1)))
      (ComputableInPolyTime.bitsAppend hsalt₁
        (SimReadsAux.selPairsWord_ppt hk₁ hu1₁ hu2₁ hbase₁ hv₁
          (ComputableInPolyTime.snd i encBits) hm₁))
      (fun a t => SimReadsAux.selGather_word (κ a) (s a) (u a) (mask a) (v a) t))
    (fun a => (bind_pure_comp (fun t : Fin (batch (κ a)).n → (shape (κ a)).Answer .output =>
        ((s a).finalSalt, fun j b => if b = recover (s a) (u a) j then v a j + t j else mask a j))
        _).symm.trans
      (SimReadsAux.selectedPayload_eq (κ a) (s a) (u a) (mask a) (v a)).symm)

/-- **X1s1: the public keys, compiled.** -/
def Compiled.publicKeys (K : (a : α) → (shape (κ a)).G → (shape (κ a)).A → (batch (κ a)).KeyCoins)
    (hK : ComputableInPolyTime (fun a => word (SimReadsAux.coinsCode (κ a)) (K a)) i encBits) :
    Compiled F (fun a => SimReadsAux.keysCode (κ a)) (fun a => Reads.publicKeys (K a)) :=
  have hk₁ := hκ.comp (ComputableInPolyTime.fst i encBits)
  have hK₁ := hK.comp (ComputableInPolyTime.fst i encBits)
  Compiled.ofEq F
    (Compiled.map F (Compiled.matrices F hF hκ)
      (fun a A => (fun p => (batch (κ a)).pubKey (A p.1) (K a p.1 p.2) : (shape (κ a)).Keys))
      (fun y => SimReadsAux.keysWord (κ y.1) y.2 (word (SimReadsAux.coinsCode (κ y.1)) (K y.1)))
      (SimReadsAux.keysWord_ppt hk₁ (ComputableInPolyTime.snd i encBits) hK₁)
      (fun a A => SimReadsAux.keysWord_exact (κ a) A (K a)))
    (fun a => (SimReadsAux.publicKeys_eq (κ a) (K a)).symm)

/-- **X1s1: the unmasking, compiled.** The extracted labels `x` and difference `δ` are
arguments (the `deliver` stage payload). -/
def Compiled.unmask (u : (a : α) → Correction (batch (κ a)))
    (hu : ComputableInPolyTime (fun a => word (flight5 (batch (κ a)) (Wire.fields (κ a))) (u a)) i
      encBits)
    (x : (a : α) → (shape (κ a)).G × (shape (κ a)).I → (batch (κ a)).L)
    (hx : ComputableInPolyTime (fun a => word (SimState.deliverLabels (κ a)) (x a)) i encBits)
    (δ : (a : α) → (batch (κ a)).L)
    (hδ : ComputableInPolyTime (fun a => word (bitsCode (label (κ a))) (δ a)) i encBits)
    (Y : (a : α) → Payload (batch (κ a)))
    (hY : ComputableInPolyTime (fun a => word (flight6 (batch (κ a)) (Wire.fields (κ a))) (Y a)) i
      encBits) :
    Compiled F (fun a => pairs (batch (κ a)) (Wire.fields (κ a)))
      (fun a => Reads.unmask (u a) (x a) (δ a) (Y a)) :=
  have hY2₁ := (PayloadAux.f6Snd_ppt hκ Y hY).comp (ComputableInPolyTime.fst i encBits)
  Compiled.ofEq F
    (Compiled.map F (SimReadsAux.unHashes F hF hκ u hu x hx δ hδ Y hY)
      (fun a t => fun j b => (Y a).2 j b + t j b)
      (fun y => addWord (word (pairs (batch (κ y.1)) (Wire.fields (κ y.1))) (Y y.1).2) y.2)
      (addWord_ppt hY2₁ (ComputableInPolyTime.snd i encBits))
      (fun a t => SimReadsAux.unmask_word (κ a) (Y a).2 t))
    (fun a => (bind_pure_comp (fun t : Fin (batch (κ a)).n → ZMod 2 → (shape (κ a)).Answer .output =>
        fun j b => (Y a).2 j b + t j b) _).symm.trans
      (SimReadsAux.unmask_eq (κ a) (u a) (x a) (δ a) (Y a)).symm)

end Programs

end QromOT.BatchOT.Grouped.Lattice.Certified
