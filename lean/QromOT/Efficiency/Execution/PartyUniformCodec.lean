import QromOT.Efficiency.Network.Ports
import QromOT.Efficiency.Setup.Uniform

/-! # Uniform validation of fixed-width party fields -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedPartyUniform

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM CertifiedNetworkPorts CertifiedSetupWords

abbrev SizedWord := ℕ × List Bool
abbrev encSizedWord := encProd encUnary encBits

def HasWidth {X : ℕ → Type} (c : ∀ k, BitCode (X k)) : Prop :=
  ComputableInPolyTime (fun k => (c k).width) encUnary encUnary

def HasValidation {X : ℕ → Type} (c : ∀ k, BitCode (X k)) : Prop :=
  ComputableInPolyTime (fun w : SizedWord => inCode (word (c w.1)) w.2) encSizedWord encBool

theorem length_word {X : Type} (c : BitCode X) (x : X) : (word c x).length = c.width :=
  List.length_ofFn

theorem inCode_iff {X : Type} (c : BitCode X) (w : List Bool) :
    inCode (word c) w = true ↔ ∃ x, word c x = w := by
  classical
  simp only [inCode, decide_eq_true_eq, Set.mem_range]

theorem word_normalize {X : Type} (c : BitCode X) (fallback : X) (w : List Bool) :
    word c (readWord c fallback w) =
      if inCode (word c) w then w else word c fallback := by
  classical
  by_cases h : ∃ x, word c x = w
  · obtain ⟨x,rfl⟩ := h
    rw [readWord_word, (inCode_iff _ _).mpr ⟨x,rfl⟩]
    rfl
  · have hfalse : inCode (word c) w = false := Bool.eq_false_iff.mpr
      (fun hw => h ((inCode_iff _ _).mp hw))
    rw [hfalse]
    simp only [ite_false, Bool.false_eq_true]
    unfold readWord
    split
    next hw =>
      generalize hd : c.dec (fun i => w[Fin.cast hw.symm i]) = result
      cases result with
      | none => rfl
      | some x =>
        apply False.elim
        apply h
        refine ⟨x,?_⟩
        change List.ofFn (c.enc x) = w
        rw [c.enc_dec _ _ hd]
        apply List.ext_getElem
        · simpa using hw.symm
        · intro i hi hj
          simp
    next => rfl

theorem normalize_ppt {X : ℕ → Type} (c : ∀ k, BitCode (X k)) (fallback : ∀ k, X k)
    (valid : HasValidation c)
    (defaultWord : ComputableInPolyTime (fun k => word (c k) (fallback k)) encUnary encBits) :
    ComputableInPolyTime (fun x : SizedWord => word (c x.1) (readWord (c x.1) (fallback x.1) x.2))
      encSizedWord encBits :=
  (valid.ite (ComputableInPolyTime.snd _ _) (defaultWord.comp (ComputableInPolyTime.fst _ _))).of_enc_eq
    fun x => by rw [word_normalize]; rfl

theorem ofFn_append {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    List.ofFn (Fin.append u v) = List.ofFn u ++ List.ofFn v := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    by_cases h : i < a
    · have hl : i < (List.ofFn u).length := by simpa using h
      rw [List.getElem_append_left hl]
      simp only [List.getElem_ofFn]
      exact Fin.append_left u v ⟨i,h⟩
    · have hv : i-a < b := by simp at hi; omega
      have he : (⟨i,by simpa using hi⟩ : Fin (a+b)) = Fin.natAdd a ⟨i-a,hv⟩ := Fin.ext (by simp; omega)
      have hl : (List.ofFn u).length ≤ i := by simpa using Nat.le_of_not_gt h
      rw [List.getElem_append_right hl]
      simp only [List.getElem_ofFn, List.length_ofFn, he]
      exact Fin.append_right u v ⟨i-a,hv⟩

theorem word_prod {X Y : Type} (A : BitCode X) (B : BitCode Y) (x : X × Y) :
    word (A.prod B) x = word A x.1 ++ word B x.2 :=
  ofFn_append _ _

theorem width_prod {X Y : ℕ → Type} {A : ∀ k, BitCode (X k)} {B : ∀ k, BitCode (Y k)}
    (ha : HasWidth A) (hb : HasWidth B) : HasWidth (fun k => (A k).prod (B k)) :=
  ComputableInPolyTime.unary_add' ha hb

theorem valid_prod_eq {X Y : Type} (A : BitCode X) (B : BitCode Y) (w : List Bool) :
    inCode (word (A.prod B)) w =
      (inCode (word A) (w.take A.width) && inCode (word B) (w.drop A.width)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, inCode_iff, inCode_iff, inCode_iff]
  constructor
  · rintro ⟨⟨x,y⟩,rfl⟩
    simp only [word_prod]
    refine ⟨⟨x,?_⟩,⟨y,?_⟩⟩
    · rw [← length_word A x]; simp
    · rw [← length_word A x]; simp
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨(x,y), by rw [word_prod,hx,hy,List.take_append_drop]⟩

theorem valid_prod {X Y : ℕ → Type} {A : ∀ k, BitCode (X k)} {B : ∀ k, BitCode (Y k)}
    (ha : HasValidation A) (hb : HasValidation B) (wa : HasWidth A) :
    HasValidation (fun k => (A k).prod (B k)) := by
  have hk : ComputableInPolyTime (Prod.fst : SizedWord → ℕ) encSizedWord encUnary :=
    ComputableInPolyTime.fst _ _
  have hw : ComputableInPolyTime (Prod.snd : SizedWord → List Bool) encSizedWord encBits :=
    ComputableInPolyTime.snd _ _
  have hh : ComputableInPolyTime (fun x : SizedWord => (A x.1).width) encSizedWord encUnary :=
    wa.comp hk
  unfold HasValidation at ha hb ⊢
  exact ((ha.comp (hk.prod (ComputableInPolyTime.bitsTakeWithInput hw hh))).bool_and'
    (hb.comp (hk.prod (ComputableInPolyTime.bitsDropWithInput hw hh)))).of_enc_eq
    (fun x => congrArg encBool (valid_prod_eq (A x.1) (B x.1) x.2))

theorem valid_transfer {X Y : ℕ → Type} (c : ∀ k, BitCode (X k)) (e : ∀ k, Y k ≃ X k)
    (h : HasValidation c) : HasValidation (fun k => (c k).transfer (e k)) := by
  unfold HasValidation at *
  apply h.of_enc_eq
  intro x
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [inCode_iff, inCode_iff]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨e x.1 u, hu⟩
  · rintro ⟨u,hu⟩
    exact ⟨(e x.1).symm u, by simpa [word,BitCode.transfer] using hu⟩

end QromOT.BatchOT.Global.CertifiedPartyUniform
