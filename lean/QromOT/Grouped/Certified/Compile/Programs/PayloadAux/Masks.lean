import QromOT.Grouped.Certified.Compile.Programs.StartAux.Plumb
import QromOT.Grouped.Certified.Compile.Kernel.Linear
import QromOT.Grouped.Reply

/-! # X1p4: the output-mask reads of the payload

The read part of `Reads.payload s M δ u` (round 4):

```
gather fun j => gather fun b =>
  fetch .output (s.finalSalt, j, b + u.2 j, lam P.π δ (b + u.2 j) (mix (P.outRow u.1 j) s.base))
```

compiled (`PayloadAux.masks`) for every fetcher with the orders, by `Compiled.gather₂` over
`Fin P.n = Fin (n k)` (`finEnum (n k)`) and `ZMod 2 = Fin 2` (`finEnum 2`). The total read
family at the outer position `j` and the inner position `j'` reads at the clamped group
`groupAt k j` and the bit `bitAt j'`. Its address word is assembled from the sender slots
(`State.sndSlotFinalSalt`, `State.sndSlotBase`), the two halves of the correction word, the index
words and the label kernels (`LinearWord.outMixWord`, `lamWord`): `bitWord`, `labWord`,
`maskInput_word`.

The gathered masks have the word of `((bitsCode (n k)).pi 2).pi (n k)`, the code of the pairs
(`masksCode_word`); `payload_word` is the word of the payload from the mask word.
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
open QromOT.BatchOT.Global.CertifiedPartyUniform (word_prod length_word)
open QromOT.BatchOT.Global.CertifiedNetworkCodecs (choice flight5 flight6)
open QromOT.BatchOT.Global.HonestQPTAddrWord renaming index → ixWord
open QromOT.BatchOT.Global.HonestQPTAddrWord (index_exact index_lift indexWidth)
open QromOT.BatchOT.Global.HonestQPTField renaming branch → headBit
open QromOT.BatchOT.Global.HonestQPTField (branch_lift)
open FS.Growing FourWay
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit)
open FourWay.LinearWord (lamWord lamWord_ppt lamWord_exact outMixWord outMixWord_ppt
  outMixWord_exact labelsCode addWord addWord_ppt addWord_exact addWord_pi branch_zmod2 choice_getD)
open FourWay.LayoutKernel (bit_word)
open StartAux (groupAt groupAt_ppt finEnum_symm_groupAt word_finEnum slot_ppt)

/-! ### Bits and positions -/

theorem branch_add (x y : ZMod 2) : branchBit (x + y) = Bool.xor (branchBit x) (branchBit y) := by
  fin_cases x <;> fin_cases y <;> rfl

/-- The bit at a natural position. -/
def bitAt (j : ℕ) : ZMod 2 := (⟨j % 2, Nat.mod_lt _ two_pos⟩ : Fin 2)

theorem bitAt_word (j : ℕ) : word bitCode (bitAt j) = ixWord 1 (j % 2) :=
  (index_exact _ _).symm

/-- The value of the group at a natural position is polynomial time. -/
theorem groupVal_ppt {I : Type} {e : I ↪ List Bool} {k j : I → ℕ}
    (hk : ComputableInPolyTime k e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => ((groupAt (k x) (j x) : Fin (n (k x))) : ℕ)) e encUnary :=
  ((ComputableInPolyTime.unary_lt' hj (n_ppt.comp hk)).ite hj
    (ComputableInPolyTime.const 0)).of_enc_eq fun x => congrArg encUnary (by simp [groupAt])

/-! ### Word kernels of the mask address -/

/-- The bit `b + u.2 g`: input `(position of b, word of u.2, g)`. -/
def bitWord (j' : ℕ) (u2w : List Bool) (g : ℕ) : List Bool :=
  addWord (ixWord 1 (j' % 2)) [u2w.getD g false]

theorem bitWord_exact (k : ℕ) (u2 : (batch k).Choice) (j' : ℕ) (g : Fin (n k)) :
    bitWord j' (word (choice (batch k)) u2) g.val = word bitCode (bitAt j' + u2 g) := by
  have h1 : ixWord 1 (j' % 2) = [branchBit (bitAt j')] := (bitAt_word j').symm.trans (bit_word _)
  have h2 : (word (choice (batch k)) u2).getD g.val false = branchBit (u2 g) := choice_getD k u2 g
  unfold bitWord
  rw [h1, h2, bit_word, branch_add]
  rfl

theorem bitWord_ppt {I : Type} {e : I ↪ List Bool} {j' g : I → ℕ} {u2w : I → List Bool}
    (hj' : ComputableInPolyTime j' e encUnary) (hu2 : ComputableInPolyTime u2w e encBits)
    (hg : ComputableInPolyTime g e encUnary) :
    ComputableInPolyTime (fun x => bitWord (j' x) (u2w x) (g x)) e encBits :=
  addWord_ppt (index_lift (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.unary_mod' hj' (ComputableInPolyTime.const 2)))
    (ComputableInPolyTime.bitsCons (ComputableInPolyTime.bitsGetDWithInput hu2 hg false)
      (ComputableInPolyTime.const []))

/-- The label `lam P.π δ x (mix (P.outRow u.1 g) s.base)`: input
`(k, δ, u.1, s.base, word of x, g)`. -/
def labWord (k : ℕ) (δw u1w basew bw : List Bool) (g : ℕ) : List Bool :=
  lamWord δw (headBit bw) (outMixWord k u1w g basew)

theorem labWord_exact (k : ℕ) (δ : (batch k).L) (u1 : (batch k).OutSeed)
    (base : (batch k).Row → (batch k).L) (x : ZMod 2) (g : Fin (n k)) :
    labWord k (word (bitsCode (label k)) δ) (word (gridCode (n k) (n k)) u1)
        (word (labelsCode k) base) (word bitCode x) g.val =
      word (bitsCode (label k)) (lam (batch k).π δ x (mix ((batch k).outRow u1 g) base)) := by
  have h1 : outMixWord k (word (gridCode (n k) (n k)) u1) g.val (word (labelsCode k) base) =
      word (batch k).labCode (mix ((batch k).outRow u1 g) base) := outMixWord_exact k u1 g base
  have h2 : headBit (word bitCode x) = branchBit x := branch_zmod2 x
  unfold labWord
  rw [h1, h2]
  exact lamWord_exact k δ x _

theorem labWord_ppt {I : Type} {e : I ↪ List Bool} {k g : I → ℕ}
    {δw u1w basew bw : I → List Bool} (hk : ComputableInPolyTime k e encUnary)
    (hδ : ComputableInPolyTime δw e encBits) (hu1 : ComputableInPolyTime u1w e encBits)
    (hbase : ComputableInPolyTime basew e encBits) (hbw : ComputableInPolyTime bw e encBits)
    (hg : ComputableInPolyTime g e encUnary) :
    ComputableInPolyTime (fun x => labWord (k x) (δw x) (u1w x) (basew x) (bw x) (g x)) e encBits :=
  lamWord_ppt hδ (branch_lift hbw) (outMixWord_ppt hk hu1 hg hbase)

/-! ### The reads -/

/-- One mask read. -/
abbrev maskRead (k : ℕ) (s : (shape k).Sender) (δ : (batch k).L) (u : Correction (batch k))
    (j : Fin (batch k).n) (b : ZMod 2) : (shape k).Code ((shape k).Answer .output) :=
  Reads.fetch (shape k) .output (s.finalSalt, j, b + u.2 j,
    lam (batch k).π δ (b + u.2 j) (mix ((batch k).outRow u.1 j) s.base))

/-- **The payload is the mask reads followed by the masking.** -/
theorem payload_eq (k : ℕ) (s : (shape k).Sender) (M : (batch k).Pairs) (δ : (batch k).L)
    (u : Correction (batch k)) :
    Reads.payload s M δ u = Reads.gather (Reads.enumFin (batch k).n) (fun j =>
      Reads.gather Reads.bitEnum fun b => maskRead k s δ u j b) >>=
      fun masks => pure (s.finalSalt, fun j b => M j b + masks j b) := rfl

/-- The address of the mask read at the outer position `j` and the inner position `j'`. -/
def maskInput (k : ℕ) (s : (shape k).Sender) (δ : (batch k).L) (u : Correction (batch k))
    (j j' : ℕ) : (shape k).Input .output :=
  (s.finalSalt, groupAt k j, bitAt j' + u.2 (groupAt k j),
    lam (batch k).π δ (bitAt j' + u.2 (groupAt k j)) (mix ((batch k).outRow u.1 (groupAt k j)) s.base))

theorem output_word (k : ℕ) (x : (shape k).Input .output) :
    word (inputCode k .output) x = word (bitsCode (n k)) x.1 ++ (word (groupCode k) x.2.1 ++
      (word bitCode x.2.2.1 ++ word (bitsCode (label k)) x.2.2.2)) := by
  change word ((bitsCode (n k)).prod ((groupCode k).prod (bitCode.prod (bitsCode (label k))))) x = _
  rw [word_prod, word_prod, word_prod]

theorem maskInput_word (k : ℕ) (s : (shape k).Sender) (δ : (batch k).L) (u : Correction (batch k))
    (j j' : ℕ) :
    word (inputCode k .output) (maskInput k s δ u j j') =
      word (bitsCode (n k)) s.finalSalt ++ (word (groupCode k) (groupAt k j) ++
        (bitWord j' (word (choice (batch k)) u.2) (groupAt k j).val ++
          labWord k (word (bitsCode (label k)) δ) (word (gridCode (n k) (n k)) u.1)
            (word (labelsCode k) s.base)
            (bitWord j' (word (choice (batch k)) u.2) (groupAt k j).val) (groupAt k j).val)) := by
  rw [output_word, bitWord_exact, labWord_exact]
  rfl

/-! ### The halves of the correction word -/

theorem corr_word (k : ℕ) (u : Correction (batch k)) :
    word (flight5 (batch k) (Wire.fields k)) u =
      word (gridCode (n k) (n k)) u.1 ++ word (choice (batch k)) u.2 :=
  word_prod _ _ _

theorem corr_fst (k : ℕ) (u : Correction (batch k)) :
    (word (flight5 (batch k) (Wire.fields k)) u).take (gridCode (n k) (n k)).width =
      word (gridCode (n k) (n k)) u.1 := by
  rw [corr_word]
  exact List.take_left' (length_word _ _)

theorem corr_snd (k : ℕ) (u : Correction (batch k)) :
    (word (flight5 (batch k) (Wire.fields k)) u).drop (gridCode (n k) (n k)).width =
      word (choice (batch k)) u.2 := by
  rw [corr_word]
  exact List.drop_left' (length_word _ _)

section Corr
variable {I : Type} {e : I ↪ List Bool} {κ : I → ℕ} (hκ : ComputableInPolyTime κ e encUnary)
  (u : (x : I) → Correction (batch (κ x)))
  (hu : ComputableInPolyTime (fun x => word (flight5 (batch (κ x)) (Wire.fields (κ x))) (u x)) e
    encBits)
include hκ hu

theorem corrFst_ppt :
    ComputableInPolyTime (fun x => word (gridCode (n (κ x)) (n (κ x))) (u x).1) e encBits :=
  (ComputableInPolyTime.bitsTakeWithInput hu (Wire.width_outSeed.comp hκ)).of_enc_eq fun x =>
    congrArg encBits (corr_fst (κ x) (u x)).symm

theorem corrSnd_ppt :
    ComputableInPolyTime (fun x => word (choice (batch (κ x))) (u x).2) e encBits :=
  (ComputableInPolyTime.bitsDropWithInput hu (Wire.width_outSeed.comp hκ)).of_enc_eq fun x =>
    congrArg encBits (corr_snd (κ x) (u x)).symm

end Corr

/-! ### The compiled mask reads -/

/-- The output code of the mask gather. -/
abbrev masksCode (k : ℕ) : BitCode (Fin (batch k).n → ZMod 2 → (shape k).Answer .output) :=
  ((((answerCode k .output).pi (Fintype.card (ZMod 2))).transfer
      (Equiv.arrowCongr (finEnum 2) (Equiv.refl _))).pi (Fintype.card (Fin (batch k).n))).transfer
    (Equiv.arrowCongr (finEnum (n k)) (Equiv.refl _))

theorem masksCode_word (k : ℕ) (t : Fin (batch k).n → ZMod 2 → (shape k).Answer .output) :
    word (masksCode k) t = word (((bitsCode (n k)).pi 2).pi (n k)) t := by
  refine (word_finEnum (((answerCode k .output).pi (Fintype.card (ZMod 2))).transfer
    (Equiv.arrowCongr (finEnum 2) (Equiv.refl _))) (n k) t).trans ?_
  rw [word_pi, word_pi]
  congr 1

section Masks
variable {Op : Type} [DecidableEq Op] {α : Type} {i : α ↪ List Bool} {κ : α → ℕ}
  (F : Fetcher Op i κ) (hF : F.Orders) (hκ : ComputableInPolyTime κ i encUnary)
  (s : (a : α) → (shape (κ a)).Sender)
  (hs : ComputableInPolyTime (fun a => word (State.sender (κ a)) (s a)) i encBits)
  (δ : (a : α) → (batch (κ a)).L)
  (hδ : ComputableInPolyTime (fun a => word (bitsCode (label (κ a))) (δ a)) i encBits)
  (u : (a : α) → Correction (batch (κ a)))
  (hu : ComputableInPolyTime (fun a => word (flight5 (batch (κ a)) (Wire.fields (κ a))) (u a)) i
    encBits)

theorem pr_ppt : ComputableInPolyTime (fun b : (α × ℕ) × ℕ => b.1.1)
    (encProd (encProd i encUnary) encUnary) i :=
  (ComputableInPolyTime.fst i encUnary).comp (ComputableInPolyTime.fst _ encUnary)

include hκ hs hδ hu in
theorem maskInput_ppt :
    ComputableInPolyTime (fun b : (α × ℕ) × ℕ =>
      word (inputCode (κ b.1.1) .output) (maskInput (κ b.1.1) (s b.1.1) (δ b.1.1) (u b.1.1) b.1.2 b.2))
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
  have hlab := labWord_ppt hk (hδ.comp hp) ((corrFst_ppt hκ u hu).comp hp)
    ((slot_ppt State.sndSlotBase hκ hs).comp hp) hbit hg
  exact (ComputableInPolyTime.bitsAppend ((slot_ppt State.sndSlotFinalSalt hκ hs).comp hp)
    (ComputableInPolyTime.bitsAppend (groupAt_ppt hk hj)
      (ComputableInPolyTime.bitsAppend hbit hlab))).of_enc_eq fun b =>
    congrArg encBits (maskInput_word _ _ _ _ _ _)

include hκ in
theorem card_n_ppt :
    ComputableInPolyTime (fun a => Fintype.card (Fin (batch (κ a)).n)) i encUnary :=
  (n_ppt.comp hκ).of_enc_eq fun a => congrArg encUnary (Fintype.card_fin (n (κ a)))

/-- **The mask reads, compiled.** -/
def masks :
    Compiled F (fun a => masksCode (κ a))
      (fun a => Reads.gather (Reads.enumFin (batch (κ a)).n) fun j =>
        Reads.gather Reads.bitEnum fun b => maskRead (κ a) (s a) (δ a) (u a) j b) :=
  Compiled.gather₂ F (ι := fun a => Fin (batch (κ a)).n) (ι' := fun _ => ZMod 2)
    (card_n_ppt hκ) (ComputableInPolyTime.const _)
    (fun a => finEnum (n (κ a))) (fun _ => finEnum 2) (fun _ => hF.fin _) (fun _ => hF.fin 2)
    (fun a => answerCode (κ a) .output) ((answerWidth .output).comp hκ)
    (fun a j b => maskRead (κ a) (s a) (δ a) (u a) j b)
    (fun a j j' => maskRead (κ a) (s a) (δ a) (u a) (groupAt (κ a) j) (bitAt j'))
    (fun _ _ _ => NoSample.fetch _ _ _)
    (fun a j j' => by
      have h1 : groupAt (κ a) j = (finEnum (n (κ a))).symm j :=
        (finEnum_symm_groupAt (κ a) j).symm
      have h2 : bitAt j' = (finEnum 2).symm j' :=
        Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_eq j'.isLt (Fintype.card_fin _)))
      exact congrArg₂ (maskRead (κ a) (s a) (δ a) (u a)) h1 h2)
    (Compiled.fetch (F.comap (encProd (encProd i encUnary) encUnary) (fun b => b.1.1) pr_ppt)
      (hκ.comp pr_ppt) .output (fun b => maskInput (κ b.1.1) (s b.1.1) (δ b.1.1) (u b.1.1) b.1.2 b.2)
      (maskInput_ppt hκ s hs δ hδ u hu))

end Masks

/-! ### The payload word -/

theorem pairs_add (k : ℕ) (M t : Fin (n k) → Fin 2 → Bits (n k)) :
    addWord (word (((bitsCode (n k)).pi 2).pi (n k)) M) (word (((bitsCode (n k)).pi 2).pi (n k)) t) =
      word (((bitsCode (n k)).pi 2).pi (n k)) (M + t) :=
  addWord_pi _ (addWord_pi _ fun a b => addWord_exact a b) M t

/-- The word of the payload from the final salt word, the pairs word and the mask word. -/
theorem payload_word (k : ℕ) (s : (shape k).Sender) (M : (batch k).Pairs)
    (t : Fin (batch k).n → ZMod 2 → (shape k).Answer .output) :
    word (bitsCode (n k)) s.finalSalt ++
        addWord (word (((bitsCode (n k)).pi 2).pi (n k)) M) (word (masksCode k) t) =
      word (flight6 (batch k) (Wire.fields k)) (s.finalSalt, fun j b => M j b + t j b) := by
  rw [masksCode_word, pairs_add]
  exact (word_prod (bitsCode (n k)) (((bitsCode (n k)).pi 2).pi (n k)) (s.finalSalt, M + t)).symm

end QromOT.BatchOT.Grouped.Lattice.Certified.PayloadAux
