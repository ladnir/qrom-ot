import QromOT.Efficiency.Sampling.WriteBatch
import QromOT.Efficiency.Reduction.Codec.Slices

/-! # Uniform projections from word-encoded products and vectors -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedRows
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact AuthenticatedLayout CertifiedNetworkPorts CertifiedSetupWords
open Turing.MultiTapeTM ComputableInPolyTime CertifiedFixed
open HonestQPTOrder HonestQPTAddrWord HonestQPTRecord HonestQPTField
open SimQPT (mainWord encode_readAddress packedReadAddress_ppt)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {D : ∀ k, CertifiedNetworkCodecs.Fields (F k)}
    {X : Type} {enc : X ↪ List Bool} {k : X → ℕ}

open HonestQPTFrame (slice_lift)
open CertifiedPartyUniform (length_word word_prod)
open HonestQPTState (rows)
open SimQPT (both)

variable {Y Z : X → Type} {c : ∀ x, BitCode (Y x)}
    {d : ∀ x, BitCode (Z x)} {v : ∀ x, Y x × Z x}

theorem projectLeft
    (hw : ComputableInPolyTime (fun x => (c x).width) enc encUnary)
    (hv : ComputableInPolyTime (fun x => word ((c x).prod (d x)) (v x)) enc encBits) :
    ComputableInPolyTime (fun x => word (c x) (v x).1) enc encBits := by
  refine (bitsTakeWithInput hv hw).of_enc_eq ?_
  intro x
  rw [word_prod,← length_word (c x) (v x).1,List.take_left]

theorem projectRight
    (hw : ComputableInPolyTime (fun x => (c x).width) enc encUnary)
    (hv : ComputableInPolyTime (fun x => word ((c x).prod (d x)) (v x)) enc encBits) :
    ComputableInPolyTime (fun x => word (d x) (v x).2) enc encBits := by
  refine (bitsDropWithInput hv hw).of_enc_eq ?_
  intro x
  rw [word_prod,← length_word (c x) (v x).1,List.drop_left]

theorem projectVector {n : X → ℕ} {f : ∀ x, Fin (n x) → Y x} {j : ∀ x, Fin (n x)}
    (hw : ComputableInPolyTime (fun x => (c x).width) enc encUnary)
    (hv : ComputableInPolyTime (fun x => word ((c x).pi (n x)) (f x)) enc encBits)
    (hj : ComputableInPolyTime (fun x => (j x).val) enc encUnary) :
    ComputableInPolyTime (fun x => word (c x) (f x (j x))) enc encBits :=
  (slice_lift hv (unary_mul' hj hw) hw).of_enc_eq fun x =>
    congrArg encBits (CertifiedFixedCodec.slice_vector (c x) (f x) (j x)).symm

theorem projectPair {f : ∀ x, ZMod 2 → Y x}
    (hw : ComputableInPolyTime (fun x => (c x).width) enc encUnary)
    (hv : ComputableInPolyTime (fun x => word (both (c x)) (f x)) enc encBits)
    (a : ZMod 2) : ComputableInPolyTime (fun x => word (c x) (f x a)) enc encBits := by
  exact projectVector (n := fun _ => 2) (j := fun _ => a)
    (f := fun x => f x) hw hv (const _)

variable [∀ k, Nonempty (F k).Row]

theorem projectRow {f : ∀ x, (F (k x)).Row → Y x}
    (hn : ComputableInPolyTime (fun x => Fintype.card (F (k x)).Row) enc encUnary)
    (hw : ComputableInPolyTime (fun x => (c x).width) enc encUnary)
    (hv : ComputableInPolyTime (fun x => word (rows (F (k x)) (c x)) (f x)) enc encBits) :
    ComputableInPolyTime (fun p : X × ℕ => word (c p.1)
      (f p.1 (atRow (F (k p.1)) p.2))) (encProd enc encUnary) encBits := by
  let j := fun p : X × ℕ => (F (k p.1)).rowEnum (atRow (F (k p.1)) p.2)
  have hj : ComputableInPolyTime (fun p => (j p).val) (encProd enc encUnary) encUnary := by
    have h := snd enc encUnary
    refine ((unary_lt' h (hn.comp (fst enc encUnary))).ite h (const 0)).of_enc_eq ?_
    intro p
    simp [j,atRow]
  have h := projectVector (X := X × ℕ) (Y := fun p => Y p.1) (enc := encProd enc encUnary)
    (n := fun p : X × ℕ => Fintype.card (F (k p.1)).Row)
    (j := j) (c := fun p => c p.1) (f := fun p => f p.1 ∘ (F (k p.1)).rowEnum.symm)
    (hw.comp (fst enc encUnary)) (hv.comp (fst enc encUnary)) hj
  simpa only [j,Function.comp_apply,Equiv.symm_apply_apply] using h

end QromOT.BatchOT.Global.CertifiedRows
