import QromOT.Efficiency.Execution.PartyUniformCodec

/-! # Uniform validation for vectors of party fields -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedPartyUniform

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM CertifiedNetworkPorts CertifiedSetupWords

theorem ofFn_getWord {n : ℕ} {w : List Bool} (h : w.length = n) :
    List.ofFn (getWord n w) = w := by
  apply List.ext_getElem
  · simpa using h.symm
  · intro i hi hj
    simp [getWord,hj]

theorem code_valid_at_width {X : Type} (c : BitCode X) (w : List Bool) (h : w.length = c.width) :
    inCode (word c) w = (c.dec (getWord c.width w)).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [inCode_iff]
  constructor
  · rintro ⟨x,rfl⟩
    change (c.dec (getWord c.width (wireWord _ (c.enc x)))).isSome = true
    simp [c.dec_enc]
  · intro hd
    cases hr : c.dec (getWord c.width w) with
    | none => simp [hr] at hd
    | some x =>
      refine ⟨x,?_⟩
      change List.ofFn (c.enc x) = w
      rw [c.enc_dec _ _ hr, ofFn_getWord h]

theorem code_invalid_wrong_width {X : Type} (c : BitCode X) (w : List Bool) (h : w.length ≠ c.width) :
    inCode (word c) w = false := by
  apply Bool.eq_false_iff.mpr
  intro hw
  obtain ⟨x, rfl⟩ := (inCode_iff _ _).mp hw
  exact h (length_word c x)

def blockAt (d : ℕ) (w : List Bool) (i : ℕ) := (w.drop (i*d)).take d

theorem ofFn_block {k d : ℕ} (v : Fin (k*d) → Bool) (i : Fin k) :
    List.ofFn (BitCode.block v i) = blockAt d (List.ofFn v) i := by
  have hmul : (i.val+1)*d ≤ k*d := Nat.mul_le_mul_right d i.isLt
  apply List.ext_getElem
  · simp only [List.length_ofFn, blockAt, List.length_take, List.length_drop]
    rw [min_eq_left]
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · intro j hj hj'
    simp only [List.getElem_ofFn, blockAt, List.getElem_take, List.getElem_drop, BitCode.block]
    congr 1
    apply Fin.ext
    simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

theorem valid_pi_eq {X : Type} (c : BitCode X) (k : ℕ) (w : List Bool) :
    inCode (word (c.pi k)) w =
      (decide (w.length = k*c.width) &&
        (List.range k).all (fun i => inCode (word c) (blockAt c.width w i))) := by
  by_cases h : w.length = k*c.width
  · have h' : w.length = (c.pi k).width := h
    rw [code_valid_at_width _ _ h', decide_eq_true h, Bool.true_and]
    let v := getWord (k*c.width) w
    have hw : List.ofFn v = w := ofFn_getWord h
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true]
    change (BitCode.piDec k c v).isSome = true ↔ _
    unfold BitCode.piDec
    constructor
    · intro hv i hi
      split at hv
      next hall =>
        let j : Fin k := ⟨i,List.mem_range.mp hi⟩
        have he : blockAt c.width w i = List.ofFn (BitCode.block v j) := by
          rw [← hw, ofFn_block]
        have hlen : (blockAt c.width w i).length = c.width := by rw [he,List.length_ofFn]
        rw [code_valid_at_width _ _ hlen, he]
        change (c.dec (getWord c.width (wireWord _ (BitCode.block v j)))).isSome = true
        rw [getWord_wireWord]
        exact hall j
      next => simp at hv
    · intro hv
      have hall (j : Fin k) : (c.dec (BitCode.block v j)).isSome := by
        have he : blockAt c.width w j = List.ofFn (BitCode.block v j) := by
          rw [← hw, ofFn_block]
        have hlen : (blockAt c.width w j).length = c.width := by rw [he,List.length_ofFn]
        have hj := hv j (List.mem_range.mpr j.isLt)
        rw [code_valid_at_width _ _ hlen, he] at hj
        change (c.dec (getWord c.width (wireWord _ (BitCode.block v j)))).isSome = true at hj
        simpa using hj
      simp [hall]
  · rw [code_invalid_wrong_width _ _ h]
    simp [h]

theorem width_pi {X : ℕ → Type} {c : ∀ k, BitCode (X k)} {len : ℕ → ℕ}
    (hc : HasWidth c) (hl : ComputableInPolyTime len encUnary encUnary) :
    HasWidth (fun k => (c k).pi (len k)) := ComputableInPolyTime.unary_mul' hl hc

theorem valid_pi {X : ℕ → Type} {c : ∀ k, BitCode (X k)} {len : ℕ → ℕ}
    (hc : HasValidation c) (hw : HasWidth c) (hl : ComputableInPolyTime len encUnary encUnary) :
    HasValidation (fun k => (c k).pi (len k)) := by
  have hk : ComputableInPolyTime (Prod.fst : SizedWord → ℕ) encSizedWord encUnary :=
    ComputableInPolyTime.fst _ _
  have hd : ComputableInPolyTime (fun x : SizedWord => (c x.1).width) encSizedWord encUnary :=
    hw.comp hk
  have ht : ComputableInPolyTime (fun x : SizedWord => len x.1) encSizedWord encUnary :=
    hl.comp hk
  have hlst : ComputableInPolyTime (Prod.snd : SizedWord → List Bool) encSizedWord encBits :=
    ComputableInPolyTime.snd _ _
  have hlen := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.length_bits_comp hlst) (ComputableInPolyTime.unary_mul' ht hd)
  let E := encProd encSizedWord encUnary
  have hin : ComputableInPolyTime (Prod.fst : SizedWord × ℕ → SizedWord) E encSizedWord :=
    ComputableInPolyTime.fst _ _
  have hi : ComputableInPolyTime (Prod.snd : SizedWord × ℕ → ℕ) E encUnary :=
    ComputableInPolyTime.snd _ _
  have hblock : ComputableInPolyTime (fun x : SizedWord × ℕ => blockAt (c x.1.1).width x.1.2 x.2) E encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput (hlst.comp hin)
        (ComputableInPolyTime.unary_mul' hi (hd.comp hin))) (hd.comp hin)
  have hv := hc.comp ((hk.comp hin).prod hblock)
  have ha := ComputableInPolyTime.allWith hv ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp ht)
  exact (hlen.bool_and' ha).of_enc_eq fun x => congrArg encBool (valid_pi_eq (c x.1) (len x.1) x.2)

end QromOT.BatchOT.Global.CertifiedPartyUniform
