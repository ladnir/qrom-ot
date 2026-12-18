import QromOT.Grouped.Certified.Compile.Programs.BodyAux.Prepare
import QromOT.Grouped.Certified.Compile.Kernel.Regev

/-! # X1p2a: the body word from the gathered reads

The last step of `Reads.makeBody` is pure: from the sender tape, the shared answer, the
gathered matrices, keys and prepared pairs it returns the body. `bodyWord` computes its
`Wire.body` word from the words of the tape and of the three gathers (codes `matrixGather`,
`keysGather`, `valuesGather`, the output codes of `Compiled.gather`/`gather₂` at the canonical
enumerations), by two loops over the groups (`headsWord`, `extrasWord`). `bodyWord_exact` is its
exactness, `bodyWord_ppt` its polynomial time bound.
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
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word word_prod width_pi)
open FS.Growing FourWay
open FourWay.LayoutKernel (blockWord blockWord_ppt pi_two_word)
open FourWay.RegevWord (encWord encWord_ppt encWord_exact)
open FourWay.State (sender)

namespace BodyAux

/-! ### Gather codes -/

/-- The word code of a gather along an enumeration (the output code of `Compiled.gather`). -/
abbrev gatherCode {X ι : Type} (c : BitCode X) {m : ℕ} (en : ι ≃ Fin m) : BitCode (ι → X) :=
  (c.pi m).transfer (Equiv.arrowCongr en (Equiv.refl X))

/-- The code of a prepared pair. -/
abbrev pairCode (k : ℕ) : BitCode ((batch k).L × (Fin 2 → (batch k).L)) :=
  (batch k).labCode.prod ((batch k).labCode.pi 2)

abbrev matrixGather (k : ℕ) : BitCode (Fin (n k) → (batch k).RowPub) :=
  gatherCode (answerCode k .matrix) (finEnum (n k))

abbrev keysGather (k : ℕ) : BitCode (Fin (n k) → Layout.Digit → (batch k).Key) :=
  gatherCode (gatherCode (batch k).keyCode digitEnum) (finEnum (n k))

abbrev valuesGather (k : ℕ) :
    BitCode (Fin (n k) → Layout.Digit → (batch k).L × (Fin 2 → (batch k).L)) :=
  gatherCode (gatherCode (pairCode k) digitEnum) (finEnum (n k))

/-! ### Index facts (closed, by `decide`) -/

theorem tail_symm_apply (k : ℕ) (h b : ZMod 2) : (shape k).tail.symm (h, b) = ![h, b] := rfl

theorem digit_pair : ∀ h b : ZMod 2, (digitEquiv ![h, b] : ℕ) = h.val + 2 * b.val := by decide

theorem tail_index₀ (k : ℕ) (h : ZMod 2) :
    (digitEnum ((shape k).tail.symm (h, 0)) : ℕ) = h.val := by
  rw [digitEnum_val, tail_symm_apply, digit_pair]
  rfl

theorem tail_index₁ (k : ℕ) (h : ZMod 2) :
    (digitEnum ((shape k).tail.symm (h, 1)) : ℕ) = h.val + 2 := by
  rw [digitEnum_val, tail_symm_apply, digit_pair]
  rfl

theorem branch_index : ∀ t : Fin (2 ^ 2), (digitEquiv (Wire.branchEquiv.symm t) : ℕ) = t.val := by
  decide

/-! ### Block reads of the gathers -/

def aBlock (k : ℕ) (aw : List Bool) (j : ℕ) : List Bool := blockWord (answerCode k .matrix).width j aw

def kBlock (k : ℕ) (kw : List Bool) (j t : ℕ) : List Bool :=
  blockWord (batch k).keyCode.width t (blockWord (gatherCode (batch k).keyCode digitEnum).width j kw)

def vBlock (k : ℕ) (vw : List Bool) (j t : ℕ) : List Bool :=
  blockWord (pairCode k).width t (blockWord (gatherCode (pairCode k) digitEnum).width j vw)

theorem aBlock_exact (k : ℕ) (A : Fin (n k) → (batch k).RowPub) (j : Fin (n k)) :
    aBlock k (word (matrixGather k) A) j = word (answerCode k .matrix) (A j) :=
  block_transfer _ (finEnum (n k)) A j

theorem kBlock_exact (k : ℕ) (K : Fin (n k) → Layout.Digit → (batch k).Key) (j : Fin (n k))
    (x : Layout.Digit) :
    kBlock k (word (keysGather k) K) j (digitEnum x) = word (batch k).keyCode (K j x) := by
  unfold kBlock
  have h := block_transfer (gatherCode (batch k).keyCode digitEnum) (finEnum (n k)) K j
  change blockWord _ (↑j) _ = _ at h
  rw [h]
  exact block_transfer _ digitEnum (K j) x

theorem vBlock_exact (k : ℕ) (V : Fin (n k) → Layout.Digit → (batch k).L × (Fin 2 → (batch k).L))
    (j : Fin (n k)) (x : Layout.Digit) :
    vBlock k (word (valuesGather k) V) j (digitEnum x) = word (pairCode k) (V j x) := by
  unfold vBlock
  have h := block_transfer (gatherCode (pairCode k) digitEnum) (finEnum (n k)) V j
  change blockWord _ (↑j) _ = _ at h
  rw [h]
  exact block_transfer _ digitEnum (V j) x

theorem pair_fst (k : ℕ) (v : (batch k).L × (Fin 2 → (batch k).L)) :
    (word (pairCode k) v).take (batch k).labCode.width = word (batch k).labCode v.1 := by
  rw [word_prod]
  exact List.take_left' (length_word _ _)

theorem pair_snd (k : ℕ) (v : (batch k).L × (Fin 2 → (batch k).L)) :
    (word (pairCode k) v).drop (batch k).labCode.width = word ((batch k).labCode.pi 2) v.2 := by
  rw [word_prod]
  exact List.drop_left' (length_word _ _)

/-! ### One ciphertext -/

/-- The ciphertext of group `j` and head `h`. -/
def headWord (k : ℕ) (sw aw kw vw : List Bool) (j h : ℕ) : List Bool :=
  encWord k (aBlock k aw j) (kBlock k kw j h ++ kBlock k kw j (h + 2))
    ((vBlock k vw j h).take (batch k).labCode.width ++
      (vBlock k vw j (h + 2)).take (batch k).labCode.width)
    (coinWord k sw j h)

theorem headWord_exact (k : ℕ) (s : (shape k).Sender) (DU : (batch k).SharedPub)
    (A : Fin (n k) → (batch k).RowPub) (K : Fin (n k) → Layout.Digit → (batch k).Key)
    (V : Fin (n k) → Layout.Digit → (batch k).L × (Fin 2 → (batch k).L))
    (j : Fin (n k)) (h : ZMod 2) :
    headWord k (word (sender k) s) (word (matrixGather k) A) (word (keysGather k) K)
        (word (valuesGather k) V) j h.val =
      word (batch k).rowCtCode ((batch k).encrypt (A j) DU
        (fun b => K j ((shape k).tail.symm (h, b))) (fun b => (V j ((shape k).tail.symm (h, b))).1)
        s.offsets (s.coins j h)) := by
  have hk₀ := kBlock_exact k K j ((shape k).tail.symm (h, 0))
  have hk₁ := kBlock_exact k K j ((shape k).tail.symm (h, 1))
  have hv₀ := vBlock_exact k V j ((shape k).tail.symm (h, 0))
  have hv₁ := vBlock_exact k V j ((shape k).tail.symm (h, 1))
  rw [tail_index₀] at hk₀ hv₀
  rw [tail_index₁] at hk₁ hv₁
  have hK : kBlock k (word (keysGather k) K) j h.val ++ kBlock k (word (keysGather k) K) j (h.val + 2) =
      word ((batch k).keyCode.pi 2) (fun b => K j ((shape k).tail.symm (h, b))) := by
    rw [pi_two_word, hk₀, hk₁]
  have hL : (vBlock k (word (valuesGather k) V) j h.val).take (batch k).labCode.width ++
      (vBlock k (word (valuesGather k) V) j (h.val + 2)).take (batch k).labCode.width =
      word ((batch k).labCode.pi 2) (fun b => (V j ((shape k).tail.symm (h, b))).1) := by
    rw [pi_two_word, hv₀, hv₁, pair_fst, pair_fst]
  unfold headWord
  rw [aBlock_exact, hK, hL, coinWord_exact]
  exact encWord_exact k (A j) DU _ _ s.offsets (s.coins j h)

theorem headWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {sw aw kw vw : I → List Bool}
    {j h : I → ℕ}
    (hk : ComputableInPolyTime k e encUnary) (hsw : ComputableInPolyTime sw e encBits)
    (haw : ComputableInPolyTime aw e encBits) (hkw : ComputableInPolyTime kw e encBits)
    (hvw : ComputableInPolyTime vw e encBits)
    (hj : ComputableInPolyTime j e encUnary) (hh : ComputableInPolyTime h e encUnary) :
    ComputableInPolyTime (fun x => headWord (k x) (sw x) (aw x) (kw x) (vw x) (j x) (h x)) e
      encBits := by
  have wA : ComputableInPolyTime (fun k => (answerCode k .matrix).width) encUnary encUnary :=
    answerWidth .matrix
  have wK : ComputableInPolyTime (fun k => (batch k).keyCode.width) encUnary encUnary :=
    Wire.width_bits keySize_ppt
  have wKK : ComputableInPolyTime (fun k => (gatherCode (batch k).keyCode digitEnum).width)
      encUnary encUnary := width_pi wK (const _)
  have wL : ComputableInPolyTime (fun k => (batch k).labCode.width) encUnary encUnary :=
    Wire.width_bits label_ppt
  have wP : ComputableInPolyTime (fun k => (pairCode k).width) encUnary encUnary :=
    unary_add' wL (width_pi wL (const 2))
  have wPP : ComputableInPolyTime (fun k => (gatherCode (pairCode k) digitEnum).width)
      encUnary encUnary := width_pi wP (const _)
  have h2 : ComputableInPolyTime (fun x => h x + 2) e encUnary := unary_add' hh (const 2)
  have kB (t : I → ℕ) (ht : ComputableInPolyTime t e encUnary) :
      ComputableInPolyTime (fun x => kBlock (k x) (kw x) (j x) (t x)) e encBits :=
    blockWord_ppt (wK.comp hk) ht (blockWord_ppt (wKK.comp hk) hj hkw)
  have vB (t : I → ℕ) (ht : ComputableInPolyTime t e encUnary) :
      ComputableInPolyTime (fun x => vBlock (k x) (vw x) (j x) (t x)) e encBits :=
    blockWord_ppt (wP.comp hk) ht (blockWord_ppt (wPP.comp hk) hj hvw)
  exact encWord_ppt hk (blockWord_ppt (wA.comp hk) hj haw)
    (bitsAppend (kB h hh) (kB _ h2))
    (bitsAppend (bitsTakeWithInput (vB h hh) (wL.comp hk))
      (bitsTakeWithInput (vB _ h2) (wL.comp hk)))
    (coinWord_ppt hk hsw hj hh)

/-! ### The two loops and the body -/

/-- The ciphertexts, group by group and head by head. -/
def headsWord (k : ℕ) (sw aw kw vw : List Bool) : List Bool :=
  (List.range (n k)).flatMap fun j => (List.range 2).flatMap fun h => headWord k sw aw kw vw j h

/-- The masked label extras, group by group and branch by branch (base-two order). -/
def extrasWord (k : ℕ) (vw : List Bool) : List Bool :=
  (List.range (n k)).flatMap fun j => (List.range (2 ^ 2)).flatMap fun t =>
    (vBlock k vw j t).drop (batch k).labCode.width

/-- **The body word**: salt, two empty offsets, the ciphertexts, the extras. -/
def bodyWord (k : ℕ) (sw aw kw vw : List Bool) : List Bool :=
  saltWord k sw ++ (headsWord k sw aw kw vw ++ extrasWord k vw)

theorem headsWord_exact (k : ℕ) (s : (shape k).Sender) (DU : (batch k).SharedPub)
    (A : Fin (n k) → (batch k).RowPub) (K : Fin (n k) → Layout.Digit → (batch k).Key)
    (V : Fin (n k) → Layout.Digit → (batch k).L × (Fin 2 → (batch k).L)) :
    headsWord k (word (sender k) s) (word (matrixGather k) A) (word (keysGather k) K)
        (word (valuesGather k) V) =
      word (((batch k).rowCtCode.pi 2).pi (n k)) (fun (i : Fin (n k)) (h : ZMod 2) =>
        (batch k).encrypt (A i) DU (fun b => K i ((shape k).tail.symm (h, b)))
          (fun b => (V i ((shape k).tail.symm (h, b))).1) s.offsets (s.coins i h)) :=
  pi_flatMap _ _ _ fun j => pi_flatMap _ _ _ fun h => headWord_exact k s DU A K V j h

theorem extrasWord_exact (k : ℕ)
    (V : Fin (n k) → Layout.Digit → (batch k).L × (Fin 2 → (batch k).L)) :
    extrasWord k (word (valuesGather k) V) =
      word ((Wire.branches ((batch k).labCode.pi 2)).pi (n k)) (fun i a => (V i a).2) :=
  pi_flatMap _ _ _ fun j => by
    change _ = word (((batch k).labCode.pi 2).pi (2 ^ 2)) (fun t => (V j (Wire.branchEquiv.symm t)).2)
    refine pi_flatMap _ _ _ fun t => ?_
    have h := vBlock_exact k V j (Wire.branchEquiv.symm t)
    rw [digitEnum_val, branch_index] at h
    rw [h, pair_snd]

theorem offset_word (k : ℕ) (o : (batch k).Offset) : word (batch k).offsetCode o = [] :=
  List.eq_nil_of_length_eq_zero (by rw [length_word]; rfl)

theorem bodyWord_exact (k : ℕ) (s : (shape k).Sender) (DU : (batch k).SharedPub)
    (A : Fin (n k) → (batch k).RowPub) (K : Fin (n k) → Layout.Digit → (batch k).Key)
    (V : Fin (n k) → Layout.Digit → (batch k).L × (Fin 2 → (batch k).L)) :
    bodyWord k (word (sender k) s) (word (matrixGather k) A) (word (keysGather k) K)
        (word (valuesGather k) V) =
      word (Wire.body k) (s.salt, s.offsets 0, s.offsets 1,
        (fun i h => (batch k).encrypt (A i) DU (fun b => K i ((shape k).tail.symm (h, b)))
          (fun b => (V i ((shape k).tail.symm (h, b))).1) s.offsets (s.coins i h)),
        fun i a => (V i a).2) := by
  unfold bodyWord
  rw [saltWord_exact, headsWord_exact k s DU, extrasWord_exact]
  refine Eq.symm ((word_prod _ _ _).trans (congrArg (_ ++ ·) ((word_prod _ _ _).trans ?_)))
  rw [offset_word, List.nil_append]
  refine (word_prod _ _ _).trans ?_
  rw [offset_word, List.nil_append]
  exact word_prod _ _ _

theorem bodyWord_ppt {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {sw aw kw vw : I → List Bool}
    (hk : ComputableInPolyTime k e encUnary) (hsw : ComputableInPolyTime sw e encBits)
    (haw : ComputableInPolyTime aw e encBits) (hkw : ComputableInPolyTime kw e encBits)
    (hvw : ComputableInPolyTime vw e encBits) :
    ComputableInPolyTime (fun x => bodyWord (k x) (sw x) (aw x) (kw x) (vw x)) e encBits := by
  have p₁ := ComputableInPolyTime.fst e encUnary
  have j₁ := ComputableInPolyTime.snd e encUnary
  have p₂ := p₁.comp (ComputableInPolyTime.fst (encProd e encUnary) encUnary)
  have j₂ := j₁.comp (ComputableInPolyTime.fst (encProd e encUnary) encUnary)
  have t₂ := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have hH : ComputableInPolyTime (fun x => headsWord (k x) (sw x) (aw x) (kw x) (vw x)) e encBits :=
    loop_ppt (f := fun p : I × ℕ => (List.range 2).flatMap fun h =>
        headWord (k p.1) (sw p.1) (aw p.1) (kw p.1) (vw p.1) p.2 h) (n_ppt.comp hk)
      (loop_ppt (f := fun q : (I × ℕ) × ℕ =>
          headWord (k q.1.1) (sw q.1.1) (aw q.1.1) (kw q.1.1) (vw q.1.1) q.1.2 q.2) (const 2)
        (headWord_ppt (hk.comp p₂) (hsw.comp p₂) (haw.comp p₂) (hkw.comp p₂) (hvw.comp p₂) j₂ t₂))
  have wL : ComputableInPolyTime (fun k => (batch k).labCode.width) encUnary encUnary :=
    Wire.width_bits label_ppt
  have wP : ComputableInPolyTime (fun k => (pairCode k).width) encUnary encUnary :=
    unary_add' wL (width_pi wL (const 2))
  have wPP : ComputableInPolyTime (fun k => (gatherCode (pairCode k) digitEnum).width)
      encUnary encUnary := width_pi wP (const _)
  have hX : ComputableInPolyTime (fun x => extrasWord (k x) (vw x)) e encBits :=
    loop_ppt (f := fun p : I × ℕ => (List.range (2 ^ 2)).flatMap fun t =>
        (vBlock (k p.1) (vw p.1) p.2 t).drop (batch (k p.1)).labCode.width) (n_ppt.comp hk)
      (loop_ppt (f := fun q : (I × ℕ) × ℕ =>
          (vBlock (k q.1.1) (vw q.1.1) q.1.2 q.2).drop (batch (k q.1.1)).labCode.width) (const _)
        (bitsDropWithInput (blockWord_ppt (wP.comp (hk.comp p₂)) t₂
          (blockWord_ppt (wPP.comp (hk.comp p₂)) j₂ (hvw.comp p₂))) (wL.comp (hk.comp p₂))))
  exact bitsAppend (saltWord_ppt hk hsw) (bitsAppend hH hX)

end BodyAux

end QromOT.BatchOT.Grouped.Lattice.Certified
