import QromOT.Grouped.Certified.Compile.Programs.PayloadAux.Masks
import QromOT.Grouped.Check

/-! # X1p4: the receiver finish

`Reads.finish r σ x Y` (round 4 at the receiver):

```
gather fun j => fetch .output (Y.1, j, σ j + (correct r σ x).2 j, mix (P.outRow r.matrix j) x)
>>= fun masks => pure fun j => Y.2 j (σ j) + masks j
```

The gather is compiled (`PayloadAux.finishMasks`) for every fetcher with the orders by
`Compiled.gather` over `Fin P.n = Fin (n k)` (`finEnum (n k)`), reading at the clamped group
`groupAt k j`. The address word is assembled from the payload halves (`f6_fst`, `f6_snd`), the
receiver matrix slot, the correction word (`LinearWord.correctWord`), the bit kernel `pairBit` and
`LinearWord.outMixWord`. The unmasking is the loop `outWord` over the groups (`outWord_exact`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.PayloadAux
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod length_word width_pi)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (choice flight5 flight6 pairs output)
open FS.Growing FourWay
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit)
open FourWay.LinearWord (outMixWord outMixWord_ppt outMixWord_exact labelsCode addWord addWord_ppt
  addWord_exact choice_getD correctWord correctWord_ppt correctWord_exact)
open FourWay.LayoutKernel (bit_word blockWord blockWord_ppt block_pi)
open StartAux (groupAt groupAt_ppt finEnum_symm_groupAt word_finEnum slot_ppt)

/-! ### Loops over the groups -/

/-- **A tuple word is a loop over the positions.** -/
theorem pi_flatMap {X : Type} (c : BitCode X) {m : ℕ} (v : Fin m → X) (f : ℕ → List Bool)
    (hf : ∀ j : Fin m, f j = word c (v j)) :
    (List.range m).flatMap f = word (c.pi m) v := by
  rw [QromOT.BatchOT.Global.SimQPT.packed_vector, List.flatMap_def, List.map_range_eq_ofFn,
    ← List.ofFn_eq_map]
  exact congrArg _ (congrArg List.ofFn (funext hf))

/-- The loop over the positions is polynomial time. -/
theorem loop_ppt {I : Type} {e : I ↪ List Bool} {m : I → ℕ} {f : I × ℕ → List Bool}
    (hm : ComputableInPolyTime m e encUnary)
    (hf : ComputableInPolyTime f (encProd e encUnary) encBits) :
    ComputableInPolyTime (fun x => (List.range (m x)).flatMap (fun j => f (x, j))) e encBits :=
  ComputableInPolyTime.flatMapToBitsWithInput (ComputableInPolyTime.range.comp hm) hf

/-! ### The halves of the payload word -/

theorem f6_word (k : ℕ) (Y : Payload (batch k)) :
    word (flight6 (batch k) (Wire.fields k)) Y =
      word (bitsCode (n k)) Y.1 ++ word (pairs (batch k) (Wire.fields k)) Y.2 :=
  word_prod _ _ _

theorem f6_fst (k : ℕ) (Y : Payload (batch k)) :
    (word (flight6 (batch k) (Wire.fields k)) Y).take (bitsCode (n k)).width =
      word (bitsCode (n k)) Y.1 := by
  rw [f6_word]
  exact List.take_left' (length_word _ _)

theorem f6_snd (k : ℕ) (Y : Payload (batch k)) :
    (word (flight6 (batch k) (Wire.fields k)) Y).drop (bitsCode (n k)).width =
      word (pairs (batch k) (Wire.fields k)) Y.2 := by
  rw [f6_word]
  exact List.drop_left' (length_word _ _)

section Halves
variable {I : Type} {e : I ↪ List Bool} {κ : I → ℕ} (hκ : ComputableInPolyTime κ e encUnary)
  (Y : (x : I) → Payload (batch (κ x)))
  (hY : ComputableInPolyTime (fun x => word (flight6 (batch (κ x)) (Wire.fields (κ x))) (Y x)) e
    encBits)
include hκ hY

theorem f6Fst_ppt :
    ComputableInPolyTime (fun x => word (bitsCode (n (κ x))) (Y x).1) e encBits :=
  (ComputableInPolyTime.bitsTakeWithInput hY ((Wire.width_bits n_ppt).comp hκ)).of_enc_eq
    fun x => congrArg encBits (f6_fst (κ x) (Y x)).symm

theorem f6Snd_ppt :
    ComputableInPolyTime (fun x => word (pairs (batch (κ x)) (Wire.fields (κ x))) (Y x).2) e
      encBits :=
  (ComputableInPolyTime.bitsDropWithInput hY ((Wire.width_bits n_ppt).comp hκ)).of_enc_eq
    fun x => congrArg encBits (f6_snd (κ x) (Y x)).symm

end Halves

/-! ### The address of a finish read -/

/-- The bit `a g + b g` from the words of two choice vectors. -/
def pairBit (aw bw : List Bool) (g : ℕ) : List Bool :=
  addWord [aw.getD g false] [bw.getD g false]

theorem pairBit_exact (k : ℕ) (a b : (batch k).Choice) (g : Fin (n k)) :
    pairBit (word (choice (batch k)) a) (word (choice (batch k)) b) g.val =
      word bitCode (a g + b g) := by
  have h1 : (word (choice (batch k)) a).getD g.val false = branchBit (a g) := choice_getD k a g
  have h2 : (word (choice (batch k)) b).getD g.val false = branchBit (b g) := choice_getD k b g
  unfold pairBit
  rw [h1, h2, bit_word, branch_add]
  rfl

theorem pairBit_ppt {I : Type} {e : I ↪ List Bool} {aw bw : I → List Bool} {g : I → ℕ}
    (ha : ComputableInPolyTime aw e encBits) (hb : ComputableInPolyTime bw e encBits)
    (hg : ComputableInPolyTime g e encUnary) :
    ComputableInPolyTime (fun x => pairBit (aw x) (bw x) (g x)) e encBits :=
  addWord_ppt
    (ComputableInPolyTime.bitsCons (ComputableInPolyTime.bitsGetDWithInput ha hg false)
      (ComputableInPolyTime.const []))
    (ComputableInPolyTime.bitsCons (ComputableInPolyTime.bitsGetDWithInput hb hg false)
      (ComputableInPolyTime.const []))

theorem outMix_exact (k : ℕ) (M : (batch k).OutSeed) (g : Fin (n k))
    (x : (batch k).Row → (batch k).L) :
    outMixWord k (word (gridCode (n k) (n k)) M) g.val (word (labelsCode k) x) =
      word (bitsCode (label k)) (mix ((batch k).outRow M g) x) :=
  outMixWord_exact k M g x

/-- One finish read. -/
abbrev finishRead (k : ℕ) (r : (shape k).Receiver) (σ : (batch k).Choice)
    (x : (batch k).Row → (batch k).L) (Y : Payload (batch k)) (j : Fin (batch k).n) :
    (shape k).Code ((shape k).Answer .output) :=
  Reads.fetch (shape k) .output (Y.1, j, σ j + (Shape.correct r σ x).2 j,
    mix ((batch k).outRow r.matrix j) x)

/-- **The finish is the reads followed by the unmasking.** -/
theorem finish_eq (k : ℕ) (r : (shape k).Receiver) (σ : (batch k).Choice)
    (x : (batch k).Row → (batch k).L) (Y : Payload (batch k)) :
    Reads.finish r σ x Y = Reads.gather (Reads.enumFin (batch k).n) (finishRead k r σ x Y) >>=
      fun masks => pure (fun j => Y.2 j (σ j) + masks j) := rfl

/-- The address of the finish read at the position `j`. -/
def finishInput (k : ℕ) (r : (shape k).Receiver) (σ : (batch k).Choice)
    (x : (batch k).Row → (batch k).L) (Y : Payload (batch k)) (j : ℕ) : (shape k).Input .output :=
  (Y.1, groupAt k j, σ (groupAt k j) + (Shape.correct r σ x).2 (groupAt k j),
    mix ((batch k).outRow r.matrix (groupAt k j)) x)

theorem finishInput_word (k : ℕ) (r : (shape k).Receiver) (σ : (batch k).Choice)
    (x : (batch k).Row → (batch k).L) (Y : Payload (batch k)) (j : ℕ) :
    word (inputCode k .output) (finishInput k r σ x Y j) =
      word (bitsCode (n k)) Y.1 ++ (word (groupCode k) (groupAt k j) ++
        (pairBit (word (choice (batch k)) σ) (word (choice (batch k)) (Shape.correct r σ x).2)
            (groupAt k j).val ++
          outMixWord k (word (gridCode (n k) (n k)) r.matrix) (groupAt k j).val
            (word (labelsCode k) x))) := by
  rw [output_word, pairBit_exact, outMix_exact]
  rfl

/-! ### The unmasking -/

/-- Entry `σ j` of pair `j` of the pairs word. -/
def selWord (w2 w : ℕ) (σw Y2w : List Bool) (j : ℕ) : List Bool :=
  blockWord w (if σw.getD j false then 1 else 0) (blockWord w2 j Y2w)

/-- The unmasked output word from the choice word, the pairs word and the mask word. -/
def outWord (k : ℕ) (σw Y2w mw : List Bool) : List Bool :=
  (List.range (n k)).flatMap fun j =>
    addWord (selWord ((bitsCode (n k)).pi 2).width (bitsCode (n k)).width σw Y2w j)
      (blockWord (bitsCode (n k)).width j mw)

theorem sel_val (b : ZMod 2) : (if branchBit b then 1 else 0 : ℕ) = Fin.val (n := 2) b := by
  fin_cases b <;> rfl

theorem outWord_exact (k : ℕ) (σ : (batch k).Choice) (Y2 : (batch k).Pairs)
    (t : Fin (batch k).n → (batch k).M) :
    outWord k (word (choice (batch k)) σ) (word (pairs (batch k) (Wire.fields k)) Y2)
        (word ((bitsCode (n k)).pi (n k)) t) =
      word (output (batch k) (Wire.fields k)) (fun j => Y2 j (σ j) + t j) := by
  unfold outWord
  refine pi_flatMap (bitsCode (n k)) (fun j => Y2 j (σ j) + t j) _ fun j => ?_
  have h1 : (word (choice (batch k)) σ).getD j.val false = branchBit (σ j) := choice_getD k σ j
  have h3 : blockWord ((bitsCode (n k)).pi 2).width j.val
      (word (pairs (batch k) (Wire.fields k)) Y2) = word ((bitsCode (n k)).pi 2) (Y2 j) :=
    block_pi _ Y2 j
  have h4 : blockWord (bitsCode (n k)).width (Fin.val (n := 2) (σ j))
      (word ((bitsCode (n k)).pi 2) (Y2 j)) = word (bitsCode (n k)) (Y2 j (σ j)) :=
    block_pi _ (Y2 j) (σ j)
  have h5 : blockWord (bitsCode (n k)).width j.val (word ((bitsCode (n k)).pi (n k)) t) =
      word (bitsCode (n k)) (t j) := block_pi _ t j
  unfold selWord
  rw [h1, sel_val, h3, h4, h5]
  exact addWord_exact _ _

theorem outWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {σw Y2w mw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hσ : ComputableInPolyTime σw e encBits)
    (hY2 : ComputableInPolyTime Y2w e encBits) (hm : ComputableInPolyTime mw e encBits) :
    ComputableInPolyTime (fun x => outWord (k x) (σw x) (Y2w x) (mw x)) e encBits := by
  have p := ComputableInPolyTime.fst e encUnary
  have j := ComputableInPolyTime.snd e encUnary
  have hw := (Wire.width_bits n_ppt).comp (hk.comp p)
  have hw2 := (width_pi (Wire.width_bits n_ppt) (ComputableInPolyTime.const 2)).comp (hk.comp p)
  have hsel := blockWord_ppt hw
    ((ComputableInPolyTime.bitsGetDWithInput (hσ.comp p) j false).ite
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0))
    (blockWord_ppt hw2 j (hY2.comp p))
  exact (loop_ppt (n_ppt.comp hk) (addWord_ppt hsel (blockWord_ppt hw j (hm.comp p)))).of_enc_eq
    fun _ => rfl

/-! ### The compiled finish reads -/

section FinishMasks
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)
  (r : (a : α) → (shape (κ a)).Receiver)
  (hr : ComputableInPolyTime (fun a => word (State.receiver (κ a)) (r a)) i encBits)
  (σ : (a : α) → (batch (κ a)).Choice)
  (hσ : ComputableInPolyTime (fun a => word (choice (batch (κ a))) (σ a)) i encBits)
  (x : (a : α) → (batch (κ a)).Row → (batch (κ a)).L)
  (hx : ComputableInPolyTime (fun a => word (labelsCode (κ a)) (x a)) i encBits)
  (Y : (a : α) → Payload (batch (κ a)))
  (hY : ComputableInPolyTime (fun a => word (flight6 (batch (κ a)) (Wire.fields (κ a))) (Y a)) i
    encBits)

include hκ hr hσ hx in
theorem corrW_ppt :
    ComputableInPolyTime (fun a => word (flight5 (batch (κ a)) (Wire.fields (κ a)))
      (Shape.correct (r a) (σ a) (x a))) i encBits :=
  (correctWord_ppt hκ (slot_ppt State.rcvSlotMatrix hκ hr) hσ hx).of_enc_eq fun a =>
    congrArg encBits (correctWord_exact (κ a) (r a) (σ a) (x a)).symm

include hκ hr hσ hx hY in
theorem finishInput_ppt :
    ComputableInPolyTime (fun b : α × ℕ =>
      word (inputCode (κ b.1) .output) (finishInput (κ b.1) (r b.1) (σ b.1) (x b.1) (Y b.1) b.2))
      (encProd i encUnary) encBits := by
  have hp := ComputableInPolyTime.fst i encUnary
  have hk := hκ.comp hp
  have hj := ComputableInPolyTime.snd i encUnary
  have hg := groupVal_ppt hk hj
  have hbit := pairBit_ppt (hσ.comp hp)
    ((corrSnd_ppt hκ _ (corrW_ppt hκ r hr σ hσ x hx)).comp hp) hg
  have hlab := outMixWord_ppt hk ((slot_ppt State.rcvSlotMatrix hκ hr).comp hp) hg (hx.comp hp)
  exact (ComputableInPolyTime.bitsAppend ((f6Fst_ppt hκ Y hY).comp hp)
    (ComputableInPolyTime.bitsAppend (groupAt_ppt hk hj)
      (ComputableInPolyTime.bitsAppend hbit hlab))).of_enc_eq fun b =>
    congrArg encBits (finishInput_word _ _ _ _ _ _)

/-- **The finish reads, compiled.** -/
def finishMasks :
    Compiled F (fun a => ((answerCode (κ a) .output).pi (Fintype.card (Fin (batch (κ a)).n))).transfer
        (Equiv.arrowCongr (finEnum (n (κ a))) (Equiv.refl _)))
      (fun a => Reads.gather (Reads.enumFin (batch (κ a)).n) (finishRead (κ a) (r a) (σ a) (x a) (Y a))) :=
  Compiled.gather F (ι := fun a => Fin (batch (κ a)).n) (card_n_ppt hκ)
    (fun a => finEnum (n (κ a))) (fun _ => hF.fin _)
    (fun a => answerCode (κ a) .output) ((answerWidth .output).comp hκ)
    (fun a j => finishRead (κ a) (r a) (σ a) (x a) (Y a) j) (fun _ _ => NoSample.fetch _ _ _)
    (fun a j => finishRead (κ a) (r a) (σ a) (x a) (Y a) (groupAt (κ a) j))
    (fun a j => congrArg (finishRead (κ a) (r a) (σ a) (x a) (Y a))
      (finEnum_symm_groupAt (κ a) j).symm)
    (Compiled.fetch (F.comap (encProd i encUnary) Prod.fst (ComputableInPolyTime.fst i encUnary))
      (hκ.comp (ComputableInPolyTime.fst i encUnary)) .output
      (fun b => finishInput (κ b.1) (r b.1) (σ b.1) (x b.1) (Y b.1) b.2)
      (finishInput_ppt hκ r hr σ hσ x hx Y hY))

end FinishMasks

end QromOT.BatchOT.Grouped.Lattice.Certified.PayloadAux
