import QromOT.Grouped.Certified.Compile.Programs.PayloadAux.Finish
import QromOT.Grouped.SimReads

/-! # X1s1: the simulator's selected payload

`Reads.selectedPayload s u mask v` (the simulated round-4 payload for a corrupt receiver):

```
gather fun j => fetch .output (s.finalSalt, j, P.π (z j), z j)      -- z j = mix (P.outRow u.1 j) s.base
>>= fun hashes => pure (s.finalSalt, fun j b => if b = recover s u j then v j + hashes j else mask j)
```

The gather is compiled (`SimReadsAux.selHashes`) for every fetcher with the orders by
`Compiled.gather` over `Fin P.n = Fin (n k)` (`finEnum (n k)`), reading at the clamped group
`groupAt k j`; its address word is assembled from the sender slots, the correction halves and
`LinearWord.outMixWord`, `piWord`. The last step is the loop `selPairsWord` over the groups
(`selPairsWord_exact`): per group, the bit `recover s u j` (`recWord`) selects which of the two
entries is the unmasked hash and which is the mask.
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
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod length_word width_pi)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (choice flight5 flight6 pairs output)
open FS.Growing FourWay
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit)
open FourWay.LinearWord (outMixWord outMixWord_ppt outMixWord_exact labelsCode addWord addWord_ppt
  addWord_exact choice_getD piBit piBit_ppt piBit_exact piWord piWord_ppt piWord_exact)
open FourWay.LayoutKernel (bit_word blockWord blockWord_ppt block_pi pi_two_word)
open StartAux (groupAt groupAt_ppt finEnum_symm_groupAt word_finEnum slot_ppt)
open PayloadAux (groupVal_ppt output_word corrFst_ppt corrSnd_ppt card_n_ppt branch_add
  pi_flatMap loop_ppt)

/-! ### The reads -/

/-- One hash read of the selected payload. -/
abbrev selRead (k : ℕ) (s : (shape k).Sender) (u : Correction (batch k)) (j : Fin (batch k).n) :
    (shape k).Code ((shape k).Answer .output) :=
  Reads.fetch (shape k) .output (s.finalSalt, j, (batch k).π (Hidden.z s u j), Hidden.z s u j)

/-- **The selected payload is the hash reads followed by the selection.** -/
theorem selectedPayload_eq (k : ℕ) (s : (shape k).Sender) (u : Correction (batch k))
    (mask : Hidden.Masks (batch k)) (v : (batch k).Output) :
    Reads.selectedPayload s u mask v = Reads.gather (Reads.enumFin (batch k).n) (selRead k s u) >>= fun hashes =>
      pure (s.finalSalt, fun j b => if b = recover s u j then v j + hashes j else mask j) := rfl

/-- The address of the hash read at the position `j`. -/
def selInput (k : ℕ) (s : (shape k).Sender) (u : Correction (batch k)) (j : ℕ) :
    (shape k).Input .output :=
  (s.finalSalt, groupAt k j, (batch k).π (mix ((batch k).outRow u.1 (groupAt k j)) s.base),
    mix ((batch k).outRow u.1 (groupAt k j)) s.base)

theorem selInput_word (k : ℕ) (s : (shape k).Sender) (u : Correction (batch k)) (j : ℕ) :
    word (inputCode k .output) (selInput k s u j) =
      word (bitsCode (n k)) s.finalSalt ++ (word (groupCode k) (groupAt k j) ++
        (piWord (outMixWord k (word (gridCode (n k) (n k)) u.1) (groupAt k j).val
            (word (labelsCode k) s.base)) ++
          outMixWord k (word (gridCode (n k) (n k)) u.1) (groupAt k j).val
            (word (labelsCode k) s.base))) := by
  rw [output_word, outMixWord_exact, piWord_exact]
  rfl

section Hashes
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)
  (s : (a : α) → (shape (κ a)).Sender)
  (hs : ComputableInPolyTime (fun a => word (State.sender (κ a)) (s a)) i encBits)
  (u : (a : α) → Correction (batch (κ a)))
  (hu : ComputableInPolyTime (fun a => word (flight5 (batch (κ a)) (Wire.fields (κ a))) (u a)) i
    encBits)

include hκ hs hu in
theorem selInput_ppt :
    ComputableInPolyTime (fun b : α × ℕ =>
      word (inputCode (κ b.1) .output) (selInput (κ b.1) (s b.1) (u b.1) b.2))
      (encProd i encUnary) encBits := by
  have hp := ComputableInPolyTime.fst i encUnary
  have hk := hκ.comp hp
  have hj := ComputableInPolyTime.snd i encUnary
  have hg := groupVal_ppt hk hj
  have hu1 := (corrFst_ppt hκ u hu).comp hp
  have hbase := (slot_ppt State.sndSlotBase hκ hs).comp hp
  have hsalt := (slot_ppt State.sndSlotFinalSalt hκ hs).comp hp
  have hmix := outMixWord_ppt hk hu1 hg hbase
  exact (ComputableInPolyTime.bitsAppend hsalt
    (ComputableInPolyTime.bitsAppend (groupAt_ppt hk hj)
      (ComputableInPolyTime.bitsAppend (piWord_ppt hmix) hmix))).of_enc_eq fun b =>
    congrArg encBits (selInput_word _ _ _ _)

/-- **The hash reads of the selected payload, compiled.** -/
def selHashes :
    Compiled F (fun a => ((answerCode (κ a) .output).pi (Fintype.card (Fin (batch (κ a)).n))).transfer
        (Equiv.arrowCongr (finEnum (n (κ a))) (Equiv.refl _)))
      (fun a => Reads.gather (Reads.enumFin (batch (κ a)).n) (selRead (κ a) (s a) (u a))) :=
  Compiled.gather F (ι := fun a => Fin (batch (κ a)).n) (card_n_ppt hκ)
    (fun a => finEnum (n (κ a))) (fun _ => hF.fin _)
    (fun a => answerCode (κ a) .output) ((answerWidth .output).comp hκ)
    (fun a j => selRead (κ a) (s a) (u a) j) (fun _ _ => NoSample.fetch _ _ _)
    (fun a j => selRead (κ a) (s a) (u a) (groupAt (κ a) j))
    (fun a j => congrArg (selRead (κ a) (s a) (u a)) (finEnum_symm_groupAt (κ a) j).symm)
    (Compiled.fetch (F.comap (encProd i encUnary) Prod.fst (ComputableInPolyTime.fst i encUnary))
      (hκ.comp (ComputableInPolyTime.fst i encUnary)) .output
      (fun b => selInput (κ b.1) (s b.1) (u b.1) b.2)
      (selInput_ppt hκ s hs u hu))

end Hashes

/-! ### The selection -/

/-- The bit `recover s u j` from the correction halves and the base labels. -/
def recBit (k : ℕ) (u1w u2w basew : List Bool) (j : ℕ) : Bool :=
  Bool.xor (u2w.getD j false) (piBit (outMixWord k u1w j basew))

theorem recBit_exact (k : ℕ) (s : (shape k).Sender) (u : Correction (batch k))
    (j : Fin (batch k).n) :
    recBit k (word (gridCode (n k) (n k)) u.1) (word (choice (batch k)) u.2)
        (word (labelsCode k) s.base) j.val = branchBit (recover s u j) := by
  unfold recBit
  rw [choice_getD, outMixWord_exact, piBit_exact]
  exact (branch_add _ _).symm

theorem recBit_ppt {I : Type} {e : I ↪ List Bool} {k j : I → ℕ} {u1w u2w basew : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hu1 : ComputableInPolyTime u1w e encBits)
    (hu2 : ComputableInPolyTime u2w e encBits) (hbase : ComputableInPolyTime basew e encBits)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => recBit (k x) (u1w x) (u2w x) (basew x) (j x)) e encBool :=
  ComputableInPolyTime.bool_xor.comp
    ((ComputableInPolyTime.bitsGetDWithInput hu2 hj false).prod
      (piBit_ppt (outMixWord_ppt hk hu1 hj hbase)))

/-- The pair of entries selected by a bit. -/
theorem sel_two {X : Type} (c : BitCode X) (r : ZMod 2) (A M : X) :
    (if branchBit r then word c M else word c A) ++ (if branchBit r then word c A else word c M) =
      word (c.pi 2) (fun b : ZMod 2 => if b = r then A else M) := by
  rw [pi_two_word]
  fin_cases r <;> rfl

/-- The pairs word of the selected payload. -/
def selPairsWord (k : ℕ) (u1w u2w basew vw tw mw : List Bool) : List Bool :=
  (List.range (n k)).flatMap fun j =>
    (if recBit k u1w u2w basew j then blockWord (bitsCode (n k)).width j mw
      else addWord (blockWord (bitsCode (n k)).width j vw) (blockWord (bitsCode (n k)).width j tw)) ++
    (if recBit k u1w u2w basew j then
        addWord (blockWord (bitsCode (n k)).width j vw) (blockWord (bitsCode (n k)).width j tw)
      else blockWord (bitsCode (n k)).width j mw)

theorem selPairsWord_exact (k : ℕ) (s : (shape k).Sender) (u : Correction (batch k))
    (mask : Hidden.Masks (batch k)) (v : (batch k).Output)
    (t : Fin (batch k).n → (shape k).Answer .output) :
    selPairsWord k (word (gridCode (n k) (n k)) u.1) (word (choice (batch k)) u.2)
        (word (labelsCode k) s.base) (word (output (batch k) (Wire.fields k)) v)
        (word ((bitsCode (n k)).pi (n k)) t) (word (gridCode (n k) (n k)) mask) =
      word (pairs (batch k) (Wire.fields k))
        (fun j b => if b = recover s u j then v j + t j else mask j) := by
  unfold selPairsWord
  refine pi_flatMap ((bitsCode (n k)).pi 2) _ _ fun j => ?_
  have hv : blockWord (bitsCode (n k)).width j.val (word ((bitsCode (n k)).pi (n k)) v) =
      word (bitsCode (n k)) (v j) := block_pi _ v j
  have ht : blockWord (bitsCode (n k)).width j.val (word ((bitsCode (n k)).pi (n k)) t) =
      word (bitsCode (n k)) (t j) := block_pi _ t j
  have hm : blockWord (bitsCode (n k)).width j.val (word ((bitsCode (n k)).pi (n k)) mask) =
      word (bitsCode (n k)) (mask j) := block_pi _ mask j
  have ha : addWord (word (bitsCode (n k)) (v j)) (word (bitsCode (n k)) (t j)) =
      word (bitsCode (n k)) (v j + t j) := addWord_exact _ _
  have hr := recBit_exact k s u j
  change (if recBit k _ _ _ j.val then blockWord _ j.val (word ((bitsCode (n k)).pi (n k)) mask)
      else addWord (blockWord _ j.val (word ((bitsCode (n k)).pi (n k)) v))
        (blockWord _ j.val (word ((bitsCode (n k)).pi (n k)) t))) ++
    (if recBit k _ _ _ j.val then addWord (blockWord _ j.val (word ((bitsCode (n k)).pi (n k)) v))
        (blockWord _ j.val (word ((bitsCode (n k)).pi (n k)) t))
      else blockWord _ j.val (word ((bitsCode (n k)).pi (n k)) mask)) = _
  rw [hr, hv, ht, hm, ha]
  exact sel_two (bitsCode (n k)) (recover s u j) (v j + t j) (mask j)

theorem selPairsWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ}
    {u1w u2w basew vw tw mw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hu1 : ComputableInPolyTime u1w e encBits)
    (hu2 : ComputableInPolyTime u2w e encBits) (hbase : ComputableInPolyTime basew e encBits)
    (hv : ComputableInPolyTime vw e encBits) (ht : ComputableInPolyTime tw e encBits)
    (hm : ComputableInPolyTime mw e encBits) :
    ComputableInPolyTime (fun x => selPairsWord (k x) (u1w x) (u2w x) (basew x) (vw x) (tw x)
      (mw x)) e encBits := by
  have p := ComputableInPolyTime.fst e encUnary
  have j := ComputableInPolyTime.snd e encUnary
  have hk₁ := hk.comp p
  have hw := (Wire.width_bits n_ppt).comp hk₁
  have hr := recBit_ppt hk₁ (hu1.comp p) (hu2.comp p) (hbase.comp p) j
  have hmb := blockWord_ppt hw j (hm.comp p)
  have hadd := addWord_ppt (blockWord_ppt hw j (hv.comp p)) (blockWord_ppt hw j (ht.comp p))
  exact (loop_ppt (n_ppt.comp hk)
    (ComputableInPolyTime.bitsAppend (hr.ite hmb hadd) (hr.ite hadd hmb))).of_enc_eq fun _ => rfl

/-- **The word of the selected payload** from the final salt word, the halves of the correction,
the base labels, the output word, the gathered hashes and the mask word. -/
theorem selPayload_word (k : ℕ) (s : (shape k).Sender) (u : Correction (batch k))
    (mask : Hidden.Masks (batch k)) (v : (batch k).Output)
    (t : Fin (batch k).n → (shape k).Answer .output) :
    word (bitsCode (n k)) s.finalSalt ++
        selPairsWord k (word (gridCode (n k) (n k)) u.1) (word (choice (batch k)) u.2)
          (word (labelsCode k) s.base) (word (output (batch k) (Wire.fields k)) v)
          (word ((bitsCode (n k)).pi (n k)) t) (word (gridCode (n k) (n k)) mask) =
      word (flight6 (batch k) (Wire.fields k))
        (s.finalSalt, fun j b => if b = recover s u j then v j + t j else mask j) := by
  rw [selPairsWord_exact]
  exact (word_prod (bitsCode (n k)) (pairs (batch k) (Wire.fields k))
    (s.finalSalt, fun j b => if b = recover s u j then v j + t j else mask j)).symm

/-- The word of the selected payload from the word of the gathered hashes (the output code of
`selHashes`). -/
theorem selGather_word (k : ℕ) (s : (shape k).Sender) (u : Correction (batch k))
    (mask : Hidden.Masks (batch k)) (v : (batch k).Output)
    (t : Fin (batch k).n → (shape k).Answer .output) :
    word (bitsCode (n k)) s.finalSalt ++
        selPairsWord k (word (gridCode (n k) (n k)) u.1) (word (choice (batch k)) u.2)
          (word (labelsCode k) s.base) (word (output (batch k) (Wire.fields k)) v)
          (word (((answerCode k .output).pi (Fintype.card (Fin (batch k).n))).transfer
            (Equiv.arrowCongr (finEnum (n k)) (Equiv.refl _))) t)
          (word (gridCode (n k) (n k)) mask) =
      word (flight6 (batch k) (Wire.fields k))
        (s.finalSalt, fun j b => if b = recover s u j then v j + t j else mask j) := by
  have hw : word (((answerCode k .output).pi (Fintype.card (Fin (batch k).n))).transfer
      (Equiv.arrowCongr (finEnum (n k)) (Equiv.refl _))) t = word ((bitsCode (n k)).pi (n k)) t :=
    word_finEnum (answerCode k .output) (n k) t
  rw [hw]
  exact selPayload_word k s u mask v t

end QromOT.BatchOT.Grouped.Lattice.Certified.SimReadsAux
