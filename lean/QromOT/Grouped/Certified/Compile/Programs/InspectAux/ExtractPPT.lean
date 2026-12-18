import QromOT.Grouped.Certified.Compile.Programs.InspectAux.Extract

/-! # X1s2: the extraction on words is polynomial time

Every kernel of `InspectAux/Extract.lean` is polynomial time in the parameter (unary), the labels
table word and the receiver tape word. The score is computed in binary (`binaryProd` of the
local set sizes); the first maximiser is a fold over the candidate list
(`argmax_getD_eq_foldl`, `foldlWith_of_bounded_growth`), every candidate at most `label k` bits.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified.InspectAux
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (width_pi)
open FS.Growing FourWay
open FourWay.LayoutKernel (blockWord blockWord_ppt branchIndex branchIndex_ppt bits_width')
open FourWay.LinearWord (addWord addWord_ppt length_addWord_le)
open CheckAux (choiceAt)

/-- The product of a list of binary naturals, by a fold of binary multiplications (as
`ComputableInPolyTime.binary_prod` of `cslib-frontier`, not built in this checkout). -/
theorem binaryProd : ComputableInPolyTime List.prod (encList encNat) encNat := by
  have hq := fst (encProd (encList encNat) encNat) encNat
  have h := foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (encB := encNat) (par := fun l : List ℕ => l) (list := fun l => l)
    (step := fun _ s a => s * a) id' id' (const 1) (binary_mul' hq.snd' (snd _ _))
    (growth := fun l => (encList encNat l).length) .self
    (fun l s a ha => by
      have := length_le_encList_of_mem encNat ha
      simp only [encNat_apply, Nat.size_eq_bits_len] at this ⊢
      have := Nat.size_mul_le s a
      omega)
  simpa only [← List.prod_eq_foldl] using h

/-- Every candidate has at most `label k` bits. -/
theorem candList_length (k : ℕ) (cw rw : List Bool) (c : List Bool) (h : c ∈ candList k cw rw) :
    c.length ≤ label k := by
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp h
  refine (length_addWord_le _ _).trans ?_
  refine (List.length_take_le _ _).trans ?_
  exact (bits_width' (label k)).le

section PPT
variable {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {cw rw : I → List Bool}
  (hk : ComputableInPolyTime k e encUnary)
include hk

theorem labAt_ppt {g t j : I → ℕ} (hc : ComputableInPolyTime cw e encBits)
    (hg : ComputableInPolyTime g e encUnary) (ht : ComputableInPolyTime t e encUnary)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => labAt (k x) (cw x) (g x) (t x) (j x)) e encBits := by
  have w1 : ComputableInPolyTime (fun x => (batch (k x)).labCode.width) e encUnary :=
    (Wire.width_bits label_ppt).comp hk
  have w2 : ComputableInPolyTime (fun x => ((batch (k x)).labCode.pi 2).width) e encUnary :=
    (width_pi (Wire.width_bits label_ppt) (const 2)).comp hk
  have w3 : ComputableInPolyTime
      (fun x => (Wire.branches ((batch (k x)).labCode.pi 2)).width) e encUnary :=
    (Wire.width_branches (width_pi (Wire.width_bits label_ppt) (const 2))).comp hk
  exact blockWord_ppt w1 hj (blockWord_ppt w2 ht (blockWord_ppt w3 hg hc))

omit hk in
theorem anchorAt_ppt {g : I → ℕ} (hr : ComputableInPolyTime rw e encBits)
    (hg : ComputableInPolyTime g e encUnary) :
    ComputableInPolyTime (fun x => anchorAt (rw x) (g x)) e encUnary :=
  branchIndex_ppt (blockWord_ppt (const 2) hg hr)

theorem candAt_ppt {g t j : I → ℕ} (hc : ComputableInPolyTime cw e encBits)
    (hr : ComputableInPolyTime rw e encBits) (hg : ComputableInPolyTime g e encUnary)
    (ht : ComputableInPolyTime t e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => candAt (k x) (cw x) (rw x) (g x) (t x) (j x)) e encBits :=
  addWord_ppt (labAt_ppt hk hc hg (anchorAt_ppt hr hg) hj) (labAt_ppt hk hc hg ht hj)

theorem zeroW_ppt : ComputableInPolyTime (fun x => zeroW (k x)) e encBits :=
  (bitsReplicate false).comp (label_ppt.comp hk)

theorem alignedAt_ppt {g t : I → ℕ} {δw : I → List Bool} (hc : ComputableInPolyTime cw e encBits)
    (hr : ComputableInPolyTime rw e encBits) (hg : ComputableInPolyTime g e encUnary)
    (ht : ComputableInPolyTime t e encUnary) (hδ : ComputableInPolyTime δw e encBits) :
    ComputableInPolyTime (fun x => alignedAt (k x) (cw x) (rw x) (g x) (t x) (δw x)) e encBool :=
  allConst (List.range 2) fun j _ =>
    have hca := candAt_ppt hk hc hr hg ht (const j)
    bool_or' (decide_eq' hca (zeroW_ppt hk)) (decide_eq' hca hδ)

theorem countAt_ppt {g : I → ℕ} {δw : I → List Bool} (hc : ComputableInPolyTime cw e encBits)
    (hr : ComputableInPolyTime rw e encBits) (hg : ComputableInPolyTime g e encUnary)
    (hδ : ComputableInPolyTime δw e encBits) :
    ComputableInPolyTime (fun x => countAt (k x) (cw x) (rw x) (g x) (δw x)) e encUnary := by
  have p := ComputableInPolyTime.fst e encUnary
  exact countPWithInput (range.comp (const 4))
    (alignedAt_ppt (hk.comp p) (hc.comp p) (hr.comp p) (hg.comp p)
      (ComputableInPolyTime.snd e encUnary) (hδ.comp p))

theorem scoreAt_ppt {δw : I → List Bool} (hc : ComputableInPolyTime cw e encBits)
    (hr : ComputableInPolyTime rw e encBits) (hδ : ComputableInPolyTime δw e encBits) :
    ComputableInPolyTime (fun x => scoreAt (k x) (cw x) (rw x) (δw x)) e encNat := by
  have p := ComputableInPolyTime.fst e encUnary
  exact binaryProd.comp (mapWithInput (range.comp (n_ppt.comp hk))
    (unary_to_binary.comp (countAt_ppt (hk.comp p) (hc.comp p) (hr.comp p)
      (ComputableInPolyTime.snd e encUnary) (hδ.comp p))))

theorem candList_ppt (hc : ComputableInPolyTime cw e encBits)
    (hr : ComputableInPolyTime rw e encBits) :
    ComputableInPolyTime (fun x => candList (k x) (cw x) (rw x)) e (encList encBits) := by
  have p := ComputableInPolyTime.fst e encUnary
  have q := ComputableInPolyTime.snd e encUnary
  exact mapWithInput (range.comp (unary_mul' (n_ppt.comp hk) (const 8)))
    (candAt_ppt (hk.comp p) (hc.comp p) (hr.comp p) (unary_div' q (const 8))
      (unary_div' (unary_mod' q (const 8)) (const 2)) (unary_mod' q (const 2)))

/-- **The extraction on words is polynomial time.** -/
theorem extractW_ppt (hc : ComputableInPolyTime cw e encBits)
    (hr : ComputableInPolyTime rw e encBits) :
    ComputableInPolyTime (fun x => extractW (k x) (cw x) (rw x)) e encBits := by
  have hl := candList_ppt hk hc hr
  have p₁ := ComputableInPolyTime.fst (encProd e encBits) encBits
  have hx := (ComputableInPolyTime.fst e encBits).comp p₁
  have hb := (ComputableInPolyTime.snd e encBits).comp p₁
  have hv := ComputableInPolyTime.snd (encProd e encBits) encBits
  have hstep : ComputableInPolyTime (fun p : (I × List Bool) × List Bool =>
      bestStep (scoreAt (k p.1.1) (cw p.1.1) (rw p.1.1)) p.1.2 p.2)
      (encProd (encProd e encBits) encBits) encBits :=
    (ComputableInPolyTime.ite (binary_lt' (scoreAt_ppt (hk.comp hx) (hc.comp hx) (hr.comp hx) hb)
      (scoreAt_ppt (hk.comp hx) (hc.comp hx) (hr.comp hx) hv)) hv hb).of_enc_eq fun p =>
      congrArg encBits (by simp only [bestStep, Function.comp_apply, decide_eq_true_eq])
  have h := foldlWith_of_bounded_growth (encA := encBits) (encL := encList encBits) (encB := encBits)
    (encP := e) (par := fun x => x) (list := fun x => (candList (k x) (cw x) (rw x)).tail)
    (init := fun x => (candList (k x) (cw x) (rw x)).headD (zeroW (k x)))
    (step := fun x => bestStep (scoreAt (k x) (cw x) (rw x))) id'
    ((listTail encBits).comp hl) (listHeadDWithInput hl (zeroW_ppt hk)) hstep
    (growth := fun x => label (k x)) (label_ppt.comp hk).polyBounded
    (fun x b v hv => by
      have hlen := candList_length (k x) (cw x) (rw x) v (List.mem_of_mem_tail hv)
      change (bestStep _ b v).length ≤ b.length + label (k x)
      unfold bestStep
      split <;> omega)
  exact h.of_enc_eq fun x => congrArg encBits (argmax_getD_eq_foldl _ _ _)

end PPT

end QromOT.BatchOT.Grouped.Lattice.Certified.InspectAux
