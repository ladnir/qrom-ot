import QromOT.Grouped.Certified.Compile.Programs.BodyAux.Stages

/-! # X1p2a: `key`, `prepare` and `makeBody` compiled

For every fetcher `F` with the order hypotheses `hF : F.Orders` and a polynomial-time unary
parameter `hκ`, and arguments given by polynomial-time code words:

* `Compiled.key`: `Reads.key K g a`, output code `(batch k).keyCode`;
* `Compiled.prepare`: `Reads.prepare s δ g a`, output code `labCode × labCode²` (the prepared
  label and the masked pad pair of the four-way codec);
* `Compiled.makeBody`: `Reads.makeBody s K δ`, output code `Wire.body k`.

`makeBody` reads the shared value, then gathers the matrices (over `G`, `finEnum`), the keys and
the prepared pairs (over `G × A`, `finEnum` then `digitEnum`, by `Compiled.gather₂`); each read
result is passed to the rest of the program as its raw word (`Compiled.bindD`, decoded with the
full codes of the gathers). The last step computes the body word from the tape and the three
gather words (`BodyAux.bodyWord`). The gathers use `hF.fin` and `hF.digit` (no D0).

Files: `BodyAux/Plumb` (decoding, `Compiled.bindD`), `Key`, `Sender`, `Prepare` (the kernels of
`key` and `prepare`), `Final` (the body word), `Gathers` (`Compiled.matrices`, `keysAll`,
`valuesAll`, the stages of `makeBody`), `Stages` (`Compiled.afterShared`, `afterMatrices`,
`afterKeys`: each stage over any fetcher with the orders).

Every program here is coin-free (`NoSample.key`, `NoSample.prepare`, `NoSample.makeBody`).

Interface for X1p2b (`reply`): `Compiled.makeBody F hF hκ s hs K hK δ hδ`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open FS.Growing FourWay
open FourWay.State (sender)
open BodyAux

/-! ### The compiled programs -/

section Programs
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)

/-- **X1p2a: `Reads.key` compiled.** -/
def Compiled.key (K : (a : α) → (shape (κ a)).First)
    (hK : ComputableInPolyTime (fun a => word (Wire.first (κ a)) (K a)) i encBits)
    (g : (a : α) → (shape (κ a)).G)
    (hg : ComputableInPolyTime (fun a => word (groupCode (κ a)) (g a)) i encBits)
    (d : (a : α) → (shape (κ a)).A)
    (hd : ComputableInPolyTime (fun a => word digitCode (d a)) i encBits) :
    Compiled F (fun a => (batch (κ a)).keyCode) (fun a => Reads.key (K a) (g a) (d a)) :=
  Compiled.keyAt F hκ K hK g hg d hd

/-- **X1p2a: `Reads.prepare` compiled.** The output is the prepared label and the masked pad
pair. -/
def Compiled.prepare (s : (a : α) → (shape (κ a)).Sender)
    (hs : ComputableInPolyTime (fun a => word (sender (κ a)) (s a)) i encBits)
    (δ : (a : α) → (batch (κ a)).L)
    (hδ : ComputableInPolyTime (fun a => word (bitsCode (label (κ a))) (δ a)) i encBits)
    (g : (a : α) → (shape (κ a)).G)
    (hg : ComputableInPolyTime (fun a => word (groupCode (κ a)) (g a)) i encBits)
    (d : (a : α) → (shape (κ a)).A)
    (hd : ComputableInPolyTime (fun a => word digitCode (d a)) i encBits) :
    Compiled F (fun a => (batch (κ a)).labCode.prod ((batch (κ a)).labCode.pi 2))
      (fun a => Reads.prepare (s a) (δ a) (g a) (d a)) :=
  Compiled.prepareAt F hκ s hs δ hδ g hg d hd

/-- **X1p2a: `Reads.makeBody` compiled**, for every fetcher with the orders, with output code
`Wire.body`. -/
def Compiled.makeBody (s : (a : α) → (shape (κ a)).Sender)
    (hs : ComputableInPolyTime (fun a => word (sender (κ a)) (s a)) i encBits)
    (k : (a : α) → (shape (κ a)).First)
    (hk : ComputableInPolyTime (fun a => word (Wire.first (κ a)) (k a)) i encBits)
    (δ : (a : α) → (batch (κ a)).L)
    (hδ : ComputableInPolyTime (fun a => word (bitsCode (label (κ a))) (δ a)) i encBits) :
    Compiled F (fun a => Wire.body (κ a)) (fun a => Reads.makeBody (s a) (k a) (δ a)) :=
  have hκ₁ := lift₁ hκ
  have hs₁ := lift₁ hs
  have hδ₁ := lift₁ hδ
  have hk₁ := lift₁ hk
  have hu : ComputableInPolyTime
      (fun a => word (inputCode (κ a) .shared) (() : (shape (κ a)).Input .shared)) i encBits :=
    (const ([] : List Bool)).of_enc_eq fun a => congrArg encBits (shared_word (κ a) ()).symm
  Compiled.ofEq F
    (Compiled.bindD F (Compiled.fetch F hκ .shared (fun _ => ()) hu)
      (fun a => answer_full (κ a) .shared)
      (fun a DU => stage₁ (s a) (k a) (δ a) DU)
      (Compiled.afterShared (Fetcher.ext F) (hF.comap _ _ _) hκ₁ (fun c => s c.1) hs₁
        (fun c => δ c.1) hδ₁
        (fun c => fullDec (answerCode (κ c.1) .shared) (answer_full (κ c.1) .shared) c.2)
        (fun c => k c.1) hk₁))
    fun a => (makeBody_eq (s a) (k a) (δ a)).symm

end Programs

end QromOT.BatchOT.Grouped.Lattice.Certified
