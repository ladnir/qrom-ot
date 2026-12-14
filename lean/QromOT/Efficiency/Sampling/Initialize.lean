import QromOT.Efficiency.Sampling.TakeWrites
import QromOT.Efficiency.Sampling.ViewStart

/-! # Compile a one-time initialization in a tagged state

A cold word has the left tag and a warm word has the right tag. The default
is used only as a total input to the initializer on the unused branch.
-/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedPrivate

open Cslib Cslib.Crypto.Protocols.UC.Quantum Turing.MultiTapeTM ComputableInPolyTime
open CertifiedFixedCodec CertifiedNetworkPorts CertifiedPartyUniform

variable {X : Type} {enc : X ↪ List Bool} {k : X → ℕ}
  {A B : ℕ → Type} {a : ∀ j, BitCode (A j)} {b : ∀ j, BitCode (B j)}

def coldPart {U V : Type} (d : U) : U ⊕ V → U
  | .inl x => x
  | .inr _ => d

private theorem take_payload {U V : Type} (a : BitCode U) (b : BitCode V) (x : U) :
    ((word (sumCode a b) (.inl x)).drop 1).take a.width = word a x := by
  rw [word_sum_inl,List.append_assoc,List.singleton_append,List.drop_succ_cons,List.drop_zero]
  rw [← length_word a x,List.take_left]

theorem initialize_ppt (wa : HasWidth a) (wb : HasWidth b)
    (d : DefaultWord a)
    (hk : ComputableInPolyTime k enc encUnary)
    (s : ∀ x, A (k x) ⊕ B (k x))
    (f : ∀ x, A (k x) → B (k x))
    (hs : ComputableInPolyTime (fun x => word (sumCode (a (k x)) (b (k x))) (s x)) enc encBits)
    (hf : ∀ c : ∀ x, A (k x), ComputableInPolyTime (fun x => word (a (k x)) (c x)) enc encBits →
      ComputableInPolyTime (fun x => word (b (k x)) (f x (c x))) enc encBits) :
    ComputableInPolyTime (fun x => word (b (k x)) ((s x).elim (f x) id)) enc encBits := by
  have test := decide_eq' (encB := encBits) (bitsTakeWithInput hs (const 1)) (const [true])
  have data := bitsDropWithInput hs (const 1)
  have hc := test.ite (d.ppt.comp hk) (bitsTakeWithInput data (wa.comp hk))
  have h := hf (fun x => coldPart (d.val (k x)) (s x)) (hc.of_enc_eq (by
    intro x
    cases s x <;> simp only [coldPart,Function.comp_apply,decide_eq_true_eq]
    · rw [take_payload]
      simp [word_sum_inl]
    · simp [word_sum_inr]))
  refine (test.ite (bitsTakeWithInput data (wb.comp hk)) h).of_enc_eq ?_
  intro x
  cases s x <;> simp only [coldPart,Function.comp_apply,decide_eq_true_eq,Sum.elim_inl,Sum.elim_inr,id_eq]
  · simp [word_sum_inl]
  · rename_i z
    rw [word_sum_inr,List.append_assoc]
    simp only [List.singleton_append,List.take_succ_cons,List.take_zero,
      List.drop_succ_cons,List.drop_zero,ite_true]
    rw [← length_word (b (k x)) z,List.take_left]

theorem injectLeft (wa : HasWidth a) (wb : HasWidth b)
    (hk : ComputableInPolyTime k enc encUnary) (y : ∀ x, A (k x))
    (hy : ComputableInPolyTime (fun x => word (a (k x)) (y x)) enc encBits) :
    ComputableInPolyTime (fun x => word (sumCode (a (k x)) (b (k x))) (.inl (y x))) enc encBits := by
  have hw := unary_sub' (unary_max.comp ((wa.comp hk).prod (wb.comp hk))) (wa.comp hk)
  exact (bitsAppend (bitsAppend (const [false]) hy) ((bitsReplicate false).comp hw)).of_enc_eq
    fun x => congrArg encBits (word_sum_inl _ _ _)

theorem injectRight (wa : HasWidth a) (wb : HasWidth b)
    (hk : ComputableInPolyTime k enc encUnary) (y : ∀ x, B (k x))
    (hy : ComputableInPolyTime (fun x => word (b (k x)) (y x)) enc encBits) :
    ComputableInPolyTime (fun x => word (sumCode (a (k x)) (b (k x))) (.inr (y x))) enc encBits := by
  have hw := unary_sub' (unary_max.comp ((wa.comp hk).prod (wb.comp hk))) (wb.comp hk)
  exact (bitsAppend (bitsAppend (const [true]) hy) ((bitsReplicate false).comp hw)).of_enc_eq
    fun x => congrArg encBits (word_sum_inr _ _ _)

end QromOT.BatchOT.Global.CertifiedPrivate
