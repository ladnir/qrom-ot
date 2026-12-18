import QromOT.Grouped.Certified.Compile.Programs.PayloadAux.Finish
import QromOT.Grouped.Certified.Compile.Kernel.LayoutAux.Words
import QromOT.Grouped.Certified.Controller.StateAux.Stage
import QromOT.Grouped.SimReads

/-! # X1s1: the simulator's unmasking of the payload

`Reads.unmask u x δ Y` (corrupt sender: the offer read off the corrupt payload with the extracted
labels `x : G × I → L` and difference `δ`):

```
gather fun j => gather fun b =>
  fetch .output (Y.1, j, b + u.2 j, lam P.π δ (b + u.2 j) (mix (P.outRow u.1 j ∘ S.coord) x))
>>= fun hash => pure fun j b => Y.2 j b + hash j b
```

It is the payload mask program (`PayloadAux.masks`) with the payload salt `Y.1` for the final
salt and the labels `x ∘ S.coord.symm` for the base: `mix (f ∘ S.coord) x = mix f (x ∘ S.coord.symm)`
(`mix_coord`), and the word of `x` in `SimState.deliverLabels` (the code of the `deliver` stage)
is the word of `x ∘ S.coord.symm` in the row code `labelsCode` (`deliver_word`), since
`S.coord = index k` is the row-major order of `G × Fin 2`. Compiled by `Compiled.gather₂` over
`Fin (n k)` and `ZMod 2` (`finEnum`), then the XOR with the pairs half of `Y` (`unmask_word`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.SimReadsAux
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod length_word)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (choice flight5 flight6 pairs)
open FS.Growing FourWay
open FourWay.LinearWord (labelsCode addWord addWord_ppt)
open FourWay.LayoutKernel (pi_pi_word pi_cast_word)
open StartAux (groupAt groupAt_ppt finEnum_symm_groupAt word_finEnum slot_ppt)
open PayloadAux (bitAt bitWord bitWord_ppt bitWord_exact labWord labWord_ppt labWord_exact
  groupVal_ppt output_word corrFst_ppt corrSnd_ppt card_n_ppt masksCode masksCode_word pairs_add
  pr_ppt f6Fst_ppt f6Snd_ppt)

/-! ### The extracted labels in row order -/

/-- Mixing over `G × I` is mixing over the rows of the relabelled vector. -/
theorem mix_coord {P : Params} {S : Shape P} (f : P.Row → ZMod 2) (x : S.G × S.I → P.L) :
    mix (f ∘ S.coord) x = mix f (x ∘ S.coord.symm) := by
  unfold mix
  refine Eq.trans ?_ (Equiv.sum_comp S.coord (fun r => f r • (x ∘ S.coord.symm) r))
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- **The word of the `deliver` labels is the row word of the relabelled vector.** -/
theorem deliver_word (k : ℕ) (x : (shape k).G × (shape k).I → (batch k).L) :
    word (SimState.deliverLabels k) x = word (labelsCode k) (x ∘ (shape k).coord.symm) := by
  have h1 : word (SimState.deliverLabels k) x =
      word (((bitsCode (label k)).pi 2).pi (n k)) (Equiv.curry _ _ _ x) := rfl
  have h2 : n k * 2 = rawRows k := Nat.mul_two (n k)
  rw [h1, pi_pi_word]
  change _ = word ((bitsCode (label k)).pi (rawRows k)) (x ∘ (shape k).coord.symm)
  rw [pi_cast_word (bitsCode (label k)) h2]
  congr 1

/-! ### The reads -/

/-- One hash read of the unmasking. -/
abbrev unRead (k : ℕ) (u : Correction (batch k)) (x : (shape k).G × (shape k).I → (batch k).L)
    (δ : (batch k).L) (Y : Payload (batch k)) (j : Fin (batch k).n) (b : ZMod 2) :
    (shape k).Code ((shape k).Answer .output) :=
  Reads.fetch (shape k) .output (Y.1, j, b + u.2 j,
    lam (batch k).π δ (b + u.2 j) (mix ((batch k).outRow u.1 j ∘ (shape k).coord) x))

/-- **The unmasking is the hash reads followed by the XOR.** -/
theorem unmask_eq (k : ℕ) (u : Correction (batch k)) (x : (shape k).G × (shape k).I → (batch k).L)
    (δ : (batch k).L) (Y : Payload (batch k)) :
    Reads.unmask u x δ Y = Reads.gather (Reads.enumFin (batch k).n) (fun j =>
      Reads.gather Reads.bitEnum fun b => unRead k u x δ Y j b) >>=
      fun hash => pure fun j b => Y.2 j b + hash j b := rfl

/-- The address of the hash read at the outer position `j` and the inner position `j'`. -/
def unInput (k : ℕ) (u : Correction (batch k)) (x : (shape k).G × (shape k).I → (batch k).L)
    (δ : (batch k).L) (Y : Payload (batch k)) (j j' : ℕ) : (shape k).Input .output :=
  (Y.1, groupAt k j, bitAt j' + u.2 (groupAt k j),
    lam (batch k).π δ (bitAt j' + u.2 (groupAt k j))
      (mix ((batch k).outRow u.1 (groupAt k j) ∘ (shape k).coord) x))

theorem unInput_word (k : ℕ) (u : Correction (batch k))
    (x : (shape k).G × (shape k).I → (batch k).L) (δ : (batch k).L) (Y : Payload (batch k))
    (j j' : ℕ) :
    word (inputCode k .output) (unInput k u x δ Y j j') =
      word (bitsCode (n k)) Y.1 ++ (word (groupCode k) (groupAt k j) ++
        (bitWord j' (word (choice (batch k)) u.2) (groupAt k j).val ++
          labWord k (word (bitsCode (label k)) δ) (word (gridCode (n k) (n k)) u.1)
            (word (SimState.deliverLabels k) x)
            (bitWord j' (word (choice (batch k)) u.2) (groupAt k j).val) (groupAt k j).val)) := by
  rw [output_word, bitWord_exact, deliver_word, labWord_exact]
  unfold unInput
  rw [mix_coord]

section Hashes
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)
  (u : (a : α) → Correction (batch (κ a)))
  (hu : ComputableInPolyTime (fun a => word (flight5 (batch (κ a)) (Wire.fields (κ a))) (u a)) i
    encBits)
  (x : (a : α) → (shape (κ a)).G × (shape (κ a)).I → (batch (κ a)).L)
  (hx : ComputableInPolyTime (fun a => word (SimState.deliverLabels (κ a)) (x a)) i encBits)
  (δ : (a : α) → (batch (κ a)).L)
  (hδ : ComputableInPolyTime (fun a => word (bitsCode (label (κ a))) (δ a)) i encBits)
  (Y : (a : α) → Payload (batch (κ a)))
  (hY : ComputableInPolyTime (fun a => word (flight6 (batch (κ a)) (Wire.fields (κ a))) (Y a)) i
    encBits)

include hκ hu hx hδ hY in
theorem unInput_ppt :
    ComputableInPolyTime (fun b : (α × ℕ) × ℕ =>
      word (inputCode (κ b.1.1) .output)
        (unInput (κ b.1.1) (u b.1.1) (x b.1.1) (δ b.1.1) (Y b.1.1) b.1.2 b.2))
      (encProd (encProd i encUnary) encUnary) encBits := by
  have hp := pr_ppt (i := i)
  have hk := hκ.comp hp
  have hj : ComputableInPolyTime (fun b : (α × ℕ) × ℕ => b.1.2)
      (encProd (encProd i encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd i encUnary).comp (ComputableInPolyTime.fst _ encUnary)
  have hj' : ComputableInPolyTime (fun b : (α × ℕ) × ℕ => b.2)
      (encProd (encProd i encUnary) encUnary) encUnary := ComputableInPolyTime.snd _ _
  have hg := groupVal_ppt hk hj
  have hbit := bitWord_ppt hj' ((corrSnd_ppt hκ u hu).comp hp) hg
  have hlab := labWord_ppt hk (hδ.comp hp) ((corrFst_ppt hκ u hu).comp hp) (hx.comp hp) hbit hg
  exact (ComputableInPolyTime.bitsAppend ((f6Fst_ppt hκ Y hY).comp hp)
    (ComputableInPolyTime.bitsAppend (groupAt_ppt hk hj)
      (ComputableInPolyTime.bitsAppend hbit hlab))).of_enc_eq fun b =>
    congrArg encBits (unInput_word _ _ _ _ _ _ _)

/-- **The hash reads of the unmasking, compiled.** -/
def unHashes :
    Compiled F (fun a => masksCode (κ a))
      (fun a => Reads.gather (Reads.enumFin (batch (κ a)).n) fun j =>
        Reads.gather Reads.bitEnum fun b => unRead (κ a) (u a) (x a) (δ a) (Y a) j b) :=
  Compiled.gather₂ F (ι := fun a => Fin (batch (κ a)).n) (ι' := fun _ => ZMod 2)
    (card_n_ppt hκ) (ComputableInPolyTime.const _)
    (fun a => finEnum (n (κ a))) (fun _ => finEnum 2) (fun _ => hF.fin _) (fun _ => hF.fin 2)
    (fun a => answerCode (κ a) .output) ((answerWidth .output).comp hκ)
    (fun a j b => unRead (κ a) (u a) (x a) (δ a) (Y a) j b)
    (fun a j j' => unRead (κ a) (u a) (x a) (δ a) (Y a) (groupAt (κ a) j) (bitAt j'))
    (fun _ _ _ => NoSample.fetch _ _ _)
    (fun a j j' => by
      have h1 : groupAt (κ a) j = (finEnum (n (κ a))).symm j :=
        (finEnum_symm_groupAt (κ a) j).symm
      have h2 : bitAt j' = (finEnum 2).symm j' :=
        Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_eq j'.isLt (Fintype.card_fin _)))
      exact congrArg₂ (unRead (κ a) (u a) (x a) (δ a) (Y a)) h1 h2)
    (Compiled.fetch (F.comap (encProd (encProd i encUnary) encUnary) (fun b => b.1.1) pr_ppt)
      (hκ.comp pr_ppt) .output
      (fun b => unInput (κ b.1.1) (u b.1.1) (x b.1.1) (δ b.1.1) (Y b.1.1) b.1.2 b.2)
      (unInput_ppt hκ u hu x hx δ hδ Y hY))

end Hashes

/-- **The word of the offer** from the pairs word of the payload and the gathered hashes. -/
theorem unmask_word (k : ℕ) (Y2 : (batch k).Pairs)
    (t : Fin (batch k).n → ZMod 2 → (shape k).Answer .output) :
    addWord (word (pairs (batch k) (Wire.fields k)) Y2) (word (masksCode k) t) =
      word (pairs (batch k) (Wire.fields k)) (fun j b => Y2 j b + t j b) := by
  rw [masksCode_word]
  exact pairs_add k Y2 t

end QromOT.BatchOT.Grouped.Lattice.Certified.SimReadsAux
