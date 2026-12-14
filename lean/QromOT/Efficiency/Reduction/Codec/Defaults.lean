import QromOT.Efficiency.Reduction.Codec.HonestUniform
import QromOT.Efficiency.Reduction.Codec.Draw

/-! # Computable canonical blanks and honest initialization framing -/

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields rows)
open CertifiedPartyUniform Turing.MultiTapeTM ComputableInPolyTime

set_option backward.isDefEq.respectTransparency false

theorem word_sum_inl {A B : Type} (a : BitCode A) (b : BitCode B) (x : A) :
    word (sumCode a b) (.inl x) =
      [false] ++ word a x ++ List.replicate (max a.width b.width - a.width) false := by
  change List.ofFn (Fin.append (BitCode.natBits (BitCode.tagWidth 2) 0)
    (BitCode.padBits _ (a.enc x))) = _
  rw [List.ofFn_fin_append, CertifiedPartyUniform.ofFn_padBits]
  · simp only [List.append_assoc, word, Function.Embedding.coeFn_mk]
    congr 3
    simp [BitCode.supWidth, Fin.univ_succ]
    rfl
  · simp [BitCode.supWidth, Fin.univ_succ]

theorem word_option_none {A : Type} (a : BitCode A) :
    word (option a) none = List.replicate (option a).width false := by
  rw [HonestQPTFrame.word_none, option_width]
  simp [HonestQPTFrame.tag, Nat.add_comm, List.replicate_succ]

/-- A designated typed fallback together with its uniformly computable word. -/
structure DefaultWord {X : ℕ → Type} (c : ∀ k, BitCode (X k)) where
  val : ∀ k, X k
  ppt : ComputableInPolyTime (fun k => word (c k) (val k)) encUnary encBits

namespace DefaultWord

noncomputable def prod {A B : ℕ → Type} {a : ∀ k, BitCode (A k)} {b : ∀ k, BitCode (B k)}
    (x : DefaultWord a) (y : DefaultWord b) : DefaultWord (fun k => (a k).prod (b k)) :=
  ⟨fun k => (x.val k,y.val k),
    (bitsAppend x.ppt y.ppt).of_enc_eq fun k => congrArg encBits (word_prod (a k) (b k) (x.val k) (y.val k))⟩

noncomputable def transfer {A B : ℕ → Type} {a : ∀ k, BitCode (A k)} (x : DefaultWord a)
    (e : ∀ k, B k ≃ A k) : DefaultWord (fun k => (a k).transfer (e k)) where
  val k := (e k).symm (x.val k)
  ppt := x.ppt.of_enc_eq fun k => by
    change encBits (word (a k) ((e k) ((e k).symm (x.val k)))) = _
    rw [Equiv.apply_symm_apply]

noncomputable def none {A : ℕ → Type} {a : ∀ k, BitCode (A k)} (h : HasWidth a) :
    DefaultWord (fun k => option (a k)) :=
  ⟨fun _ => Option.none, ((bitsReplicate false).comp (width_option h)).of_enc_eq
    fun k => congrArg encBits (word_option_none (a k))⟩

noncomputable def vector {A : ℕ → Type} {a : ∀ k, BitCode (A k)}
    (x : DefaultWord a) {n : ℕ → ℕ} (hn : ComputableInPolyTime n encUnary encUnary) :
    DefaultWord (fun k => (a k).pi (n k)) where
  val k _ := x.val k
  ppt := by
    apply SimQPT.packed_vector_ppt _ _ hn (fun p => word (a p.1) (x.val p.1))
      (x.ppt.comp (fst _ _))
    intros; rfl

noncomputable def sumLeft {A B : ℕ → Type} {a : ∀ k, BitCode (A k)} {b : ∀ k, BitCode (B k)}
    (x : DefaultWord a) (ha : HasWidth a) (hb : HasWidth b) :
    DefaultWord (fun k => sumCode (a k) (b k)) where
  val k := .inl (x.val k)
  ppt := by
    have hpad := (bitsReplicate false).comp ((unary_sub).comp ((unary_max.comp (ha.prod hb)).prod ha))
    refine (bitsAppend (bitsAppend (const [false]) x.ppt) hpad).of_enc_eq fun k => ?_
    exact congrArg encBits (word_sum_inl _ _ _)

end DefaultWord

variable {F : ℕ → Params} {T : ∀ k, TapeFields (F k)} {D : ∀ k, Fields (F k)}
  {H : ∀ k, RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}
  {matrix : ∀ k, BitCode (F k).RowPub}

theorem word_passiveFront_none (P : Params) (D : Fields P) :
    word (passiveFront P D) none = List.replicate (passiveFront P D).width false :=
  word_option_none _

noncomputable def honestDefault (cold : DefaultWord (fun k => honestCoins (F k) (T k) (D k) (tail k)))
    (w : HonestQPTFrame.FieldWidths F D T) (v : HonestQPTFrame.FieldValidity F D T)
    (ht : UniformCode tail) (hm : UniformCode matrix) :
    DefaultWord (fun k => honestPrefix (F k) (T k) (D k) (tail k) (matrix k)) :=
  (cold.sumLeft (uniform_honestCoins w v ht).width
    ((uniform_honestWrites w v hm).prod (uniform_honestWarm w v)).width).prod
    ⟨fun _ => none, ((bitsReplicate false).comp (uniform_passiveFront w v).width).of_enc_eq
      fun k => congrArg encBits (word_passiveFront_none (F k) (D k))⟩

end QromOT.BatchOT.Global.CertifiedFixedCodec
