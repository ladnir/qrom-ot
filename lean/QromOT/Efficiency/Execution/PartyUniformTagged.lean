import QromOT.Efficiency.Execution.PartyUniformVector

/-! # Uniform tag, payload and canonical padding validation -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedPartyUniform

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM CertifiedNetworkPorts CertifiedSetupWords

theorem ofFn_padBits {a b : ℕ} (h : a ≤ b) (u : Fin a → Bool) :
    List.ofFn (BitCode.padBits b u) = List.ofFn u ++ List.replicate (b-a) false := by
  apply List.ext_getElem
  · simp
    omega
  · intro i hi hj
    by_cases hi' : i < a
    · have hl : i < (List.ofFn u).length := by simpa using hi'
      rw [List.getElem_append_left hl]
      simp [BitCode.padBits,hi']
    · have hl : (List.ofFn u).length ≤ i := by simpa using Nat.le_of_not_gt hi'
      rw [List.getElem_append_right hl]
      simp [BitCode.padBits,hi']

variable {t : ℕ} {X : ℕ → Fin t → Type} {A : ∀ k i, BitCode (X k i)}

abbrev maxWidth (A : ∀ k i, BitCode (X k i)) (k : ℕ) : ℕ :=
  BitCode.supWidth (Equiv.refl (Fin t)) (A k)

theorem maxWidth_ppt (h : ∀ i, HasWidth (fun k => A k i)) :
    ComputableInPolyTime (maxWidth A) encUnary encUnary := by
  unfold maxWidth BitCode.supWidth
  simp only [Equiv.refl_symm,Equiv.refl_apply]
  classical
  generalize (Finset.univ : Finset (Fin t)) = s
  induction s using Finset.induction_on with
  | empty => exact ComputableInPolyTime.const 0
  | @insert i s hi ih =>
    simp only [Finset.sup_insert]
    exact ComputableInPolyTime.unary_max.comp ((h i).prod ih)

theorem width_tagged (h : ∀ i, HasWidth (fun k => A k i)) :
    HasWidth (fun k => BitCode.tagged (A k)) :=
  ComputableInPolyTime.unary_add' (ComputableInPolyTime.const _) (maxWidth_ppt h)

abbrev tagWord (i : Fin t) : List Bool := List.ofFn (BitCode.natBits (BitCode.tagWidth t) i.val)

theorem word_tagged (k : ℕ) (i : Fin t) (x : X k i) :
    word (BitCode.tagged (A k)) ⟨i,x⟩ =
      tagWord i ++ word (A k i) x ++ List.replicate (maxWidth A k - (A k i).width) false := by
  change List.ofFn (BitCode.taggedEnc (Equiv.refl _) (A k) ⟨i,x⟩) = _
  rw [BitCode.taggedEnc, ofFn_append, ofFn_padBits (BitCode.le_supWidth _ _ i), List.append_assoc]
  rfl

def tagBranch (A : ∀ k i, BitCode (X k i)) (i : Fin t) (x : SizedWord) : Bool :=
  let ts := BitCode.tagWidth t
  let ws := (A x.1 i).width
  decide (x.2.take ts = tagWord i) &&
    inCode (word (A x.1 i)) ((x.2.drop ts).take ws) &&
    decide ((x.2.drop (ts+ws)) = List.replicate (maxWidth A x.1-ws) false)

theorem valid_tagged_eq (k : ℕ) (w : List Bool) :
    inCode (word (BitCode.tagged (A k))) w = (List.finRange t).any (fun i => tagBranch A i (k,w)) := by
  apply Bool.eq_iff_iff.mpr
  rw [inCode_iff,List.any_eq_true]
  constructor
  · rintro ⟨⟨i,x⟩,rfl⟩
    refine ⟨i,List.mem_finRange _,?_⟩
    simp only [tagBranch, Bool.and_eq_true, decide_eq_true_eq, word_tagged, inCode_iff]
    have htag : (tagWord i).length = BitCode.tagWidth t := List.length_ofFn
    refine ⟨⟨?_, ⟨x,?_⟩⟩,?_⟩
    · rw [← htag]; simp
    · rw [← htag, ← length_word (A k i) x]; simp
    · rw [← List.drop_drop, ← htag, ← length_word (A k i) x]; simp
  · rintro ⟨i,_,hi⟩
    simp only [tagBranch, Bool.and_eq_true, decide_eq_true_eq, inCode_iff] at hi
    obtain ⟨⟨htag, x, hword⟩,htail⟩ := hi
    refine ⟨⟨i,x⟩,?_⟩
    rw [word_tagged, ← htag,hword,← htail]
    rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem tagBranch_ppt (valid : ∀ i, HasValidation (fun k => A k i))
    (width : ∀ i, HasWidth (fun k => A k i)) (i : Fin t) :
    ComputableInPolyTime (tagBranch A i) encSizedWord encBool := by
  let ts := BitCode.tagWidth t
  have hk : ComputableInPolyTime (Prod.fst : SizedWord → ℕ) encSizedWord encUnary :=
    ComputableInPolyTime.fst _ _
  have hw : ComputableInPolyTime (Prod.snd : SizedWord → List Bool) encSizedWord encBits :=
    ComputableInPolyTime.snd _ _
  have ht : ComputableInPolyTime (fun _ : SizedWord => ts) encSizedWord encUnary :=
    ComputableInPolyTime.const ts
  have hp : ComputableInPolyTime (fun x : SizedWord => (A x.1 i).width) encSizedWord encUnary :=
    (width i).comp hk
  have hm : ComputableInPolyTime (fun x : SizedWord => maxWidth A x.1) encSizedWord encUnary :=
    (maxWidth_ppt width).comp hk
  have h₁ := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.bitsTakeWithInput hw ht) (ComputableInPolyTime.const (tagWord i))
  have h₂ := (valid i).comp
    (hk.prod (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hw ht) hp))
  have h₃ := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.bitsDropWithInput hw (ComputableInPolyTime.unary_add' ht hp))
    ((ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.unary_sub' hm hp))
  exact (h₁.bool_and' h₂).bool_and' h₃

theorem valid_tagged (valid : ∀ i, HasValidation (fun k => A k i))
    (width : ∀ i, HasWidth (fun k => A k i)) :
    HasValidation (fun k => BitCode.tagged (A k)) := by
  have h (l : List (Fin t)) : ComputableInPolyTime
      (fun x : SizedWord => l.any fun i => tagBranch A i x) encSizedWord encBool := by
    induction l with
    | nil => exact ComputableInPolyTime.const false
    | cons i l ih => exact (tagBranch_ppt valid width i).bool_or' ih
  exact (h (List.finRange t)).of_enc_eq fun x =>
    congrArg encBool (valid_tagged_eq x.1 x.2)

theorem word_tagged_single {Y : Fin t → Type} (B : ∀ i, BitCode (Y i))
    (i : Fin t) (x : Y i) :
    word (BitCode.tagged B) ⟨i,x⟩ =
      tagWord i ++ word (B i) x ++ List.replicate
        (BitCode.supWidth (Equiv.refl (Fin t)) B - (B i).width) false :=
  word_tagged (A := fun _ => B) 0 i x

end QromOT.BatchOT.Global.CertifiedPartyUniform
