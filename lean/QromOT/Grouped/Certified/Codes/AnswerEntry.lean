import QromOT.Grouped.Certified.Codes.Answer

/-! # W2a: uniform validation of programmed table entries

A programming request of the setup port writes entries `(x, v)` with `v : (shape k).Value x`.
As in the binary `CertifiedSetupWords.entryEnc`, the word of an entry for the target session `s`
is the address word of `(s, x)` followed by the answer word of `v` (`entryWord`, `entryWord_eq`).

`entryValid` is the uniform validator the setup-port normalization needs
(`CertifiedSetupWords.uniform_requestNorm_of_entryValidation` in the binary development): for
each of the twelve purposes it checks that the prefix is an address word of the target session
with that purpose's tag, that the next bits are an answer code, and that the rest is zero.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing FS.Asym
open Global Global.CertifiedPartyUniform Global.CertifiedNetworkPorts

variable {Sid : Type} [Session Sid]

/-- **The word of an entry** `(x, v)` for the session `s`. -/
def entryWord (Sid : Type) [Session Sid] (k : ℕ) (s : Sid) :
    (Σ x : (shape k).Address, (shape k).Value x) ↪ List Bool where
  toFun r := word (addressCode Sid k) (s, r.1) ++ List.ofFn (answerEmb k r.1 r.2)
  inj' := by
    rintro ⟨x, v⟩ ⟨y, u⟩ h
    have hl : (word (addressCode Sid k) (s, x)).length = (word (addressCode Sid k) (s, y)).length := by
      rw [length_word, length_word]
    obtain ⟨h1, h2⟩ := List.append_inj h hl
    have hxy := congrArg Prod.snd ((word (addressCode Sid k)).injective h1)
    simp only at hxy
    subst hxy
    have hv : v = u := (answerEmb k x).injective (List.ofFn_injective h2)
    rw [hv]

theorem entryWord_eq (k : ℕ) (s : Sid) (r : Σ x : (shape k).Address, (shape k).Value x) :
    entryWord Sid k s r = List.ofFn (Fin.append ((addressCode Sid k).enc (s, r.1)) (answerEmb k r.1 r.2)) :=
  (ofFn_append _ _).symm

theorem inCode_iff' {α : Type} (e : α ↪ List Bool) (w : List Bool) :
    CertifiedSetupWords.inCode e w = true ↔ ∃ x, e x = w := by
  classical
  simp only [CertifiedSetupWords.inCode, decide_eq_true_eq, Set.mem_range]

/-- The test for entries of the purpose `d`. -/
def entryBranch (s : Sid) (d : Purpose) (p : SizedWord) : Bool :=
  CertifiedSetupWords.inCode (word (addressCode Sid p.1)) (p.2.take (addressCode Sid p.1).width) &&
  decide (sidPart Sid (p.2.take (addressCode Sid p.1).width) = word Session.wire s) &&
  decide (tagPart Sid (p.2.take (addressCode Sid p.1).width) = tagWord (purposeIndex d)) &&
  CertifiedSetupWords.inCode (word (answerCode p.1 d))
    ((p.2.drop (addressCode Sid p.1).width).take (answerCode p.1 d).width) &&
  decide ((p.2.drop (addressCode Sid p.1).width).drop (answerCode p.1 d).width =
    List.replicate (answerSize p.1 - (answerCode p.1 d).width) false)

theorem entryBranch_sound (s : Sid) (d : Purpose) (p : SizedWord)
    (h : entryBranch s d p = true) : CertifiedSetupWords.inCode (entryWord Sid p.1 s) p.2 = true := by
  obtain ⟨k, w⟩ := p
  simp only [entryBranch, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ha, hs⟩, ht⟩, hv⟩, hp⟩ := h
  obtain ⟨⟨s', ⟨d', x⟩⟩, hx⟩ := (inCode_iff _ _).mp ha
  rw [← hx, sidPart_word] at hs
  rw [← hx, tagPart_word] at ht
  have hs' : s' = s := (word Session.wire).injective hs
  have hd : d' = d := tagWord_injective ht
  subst hs' hd
  obtain ⟨v, hv⟩ := (inCode_iff _ _).mp hv
  refine (inCode_iff' _ _).mpr ⟨⟨⟨d', x⟩, v⟩, ?_⟩
  change word (addressCode Sid k) (s', ⟨d', x⟩) ++ List.ofFn (answerEmb k ⟨d', x⟩ v) = w
  rw [answer_word, hv, hx, ← hp, List.take_append_drop, List.take_append_drop]

theorem entryBranch_complete (k : ℕ) (s : Sid) (r : Σ x : (shape k).Address, (shape k).Value x) :
    entryBranch s r.1.1 (k, entryWord Sid k s r) = true := by
  obtain ⟨⟨d, x⟩, v⟩ := r
  have hw : entryWord Sid k s ⟨⟨d, x⟩, v⟩ =
      word (addressCode Sid k) (s, ⟨d, x⟩) ++
        (word (answerCode k d) v ++ List.replicate (answerSize k - (answerCode k d).width) false) := by
    change word (addressCode Sid k) (s, ⟨d, x⟩) ++ List.ofFn (answerEmb k ⟨d, x⟩ v) = _
    rw [answer_word]
  have h1 : (entryWord Sid k s ⟨⟨d, x⟩, v⟩).take (addressCode Sid k).width =
      word (addressCode Sid k) (s, ⟨d, x⟩) := by
    rw [hw, ← length_word (addressCode Sid k) (s, ⟨d, x⟩)]; simp
  have h2 : (entryWord Sid k s ⟨⟨d, x⟩, v⟩).drop (addressCode Sid k).width =
      word (answerCode k d) v ++ List.replicate (answerSize k - (answerCode k d).width) false := by
    rw [hw, ← length_word (addressCode Sid k) (s, ⟨d, x⟩)]; simp
  have h3 : (word (answerCode k d) v ++
      List.replicate (answerSize k - (answerCode k d).width) false).take (answerCode k d).width =
      word (answerCode k d) v := by rw [← length_word (answerCode k d) v]; simp
  have h4 : (word (answerCode k d) v ++
      List.replicate (answerSize k - (answerCode k d).width) false).drop (answerCode k d).width =
      List.replicate (answerSize k - (answerCode k d).width) false := by
    rw [← length_word (answerCode k d) v]; simp
  simp only [entryBranch, Bool.and_eq_true, decide_eq_true_eq]
  rw [h1, h2, h3, h4, sidPart_word, tagPart_word]
  exact ⟨⟨⟨⟨(inCode_iff _ _).mpr ⟨_, rfl⟩, rfl⟩, rfl⟩, (inCode_iff _ _).mpr ⟨_, rfl⟩⟩, rfl⟩

theorem entryBranch_ppt (s : Sid) (d : Purpose) :
    ComputableInPolyTime (entryBranch s d) encSizedWord encBool := by
  have hk : ComputableInPolyTime (Prod.fst : SizedWord → ℕ) encSizedWord encUnary :=
    ComputableInPolyTime.fst _ _
  have hw : ComputableInPolyTime (Prod.snd : SizedWord → List Bool) encSizedWord encBits :=
    ComputableInPolyTime.snd _ _
  have hA : ComputableInPolyTime (fun p : SizedWord => (addressCode Sid p.1).width) encSizedWord
      encUnary := (addressWidth_ppt Sid).comp hk
  have hB : ComputableInPolyTime (fun p : SizedWord => (answerCode p.1 d).width) encSizedWord
      encUnary := (answerWidth d).comp hk
  have ha : ComputableInPolyTime (fun p : SizedWord => p.2.take (addressCode Sid p.1).width)
      encSizedWord encBits := bitsTakeWithInput hw hA
  have hb : ComputableInPolyTime (fun p : SizedWord => p.2.drop (addressCode Sid p.1).width)
      encSizedWord encBits := bitsDropWithInput hw hA
  have c1 := (addressValidity Sid).comp (hk.prod ha)
  have c2 := decide_eq' ((sidPart_ppt Sid).comp ha) (const (word Session.wire s))
  have c3 := decide_eq' ((tagPart_ppt Sid).comp ha) (const (tagWord (purposeIndex d)))
  have c4 := (answerValidity d).comp (hk.prod (bitsTakeWithInput hb hB))
  have c5 := decide_eq' (bitsDropWithInput hb hB)
    ((bitsReplicate false).comp (unary_sub' (answerSize_ppt.comp hk) hB))
  exact (((c1.bool_and' c2).bool_and' c3).bool_and' c4).bool_and' c5

/-- **Uniform validation of entry words** for the target session `s`. -/
theorem entryValid (s : Sid) :
    ComputableInPolyTime (fun p : SizedWord => CertifiedSetupWords.inCode (entryWord Sid p.1 s) p.2)
      encSizedWord encBool := by
  have h (l : List (Fin 12)) : ComputableInPolyTime
      (fun p : SizedWord => l.any fun i => entryBranch s (purposeIndex.symm i) p)
      encSizedWord encBool := by
    induction l with
    | nil => exact const false
    | cons i l ih => exact (entryBranch_ppt s (purposeIndex.symm i)).bool_or' ih
  apply (h (List.finRange 12)).of_enc_eq
  rintro ⟨k, w⟩
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · intro hw
    change CertifiedSetupWords.inCode (entryWord Sid k s) w = true at hw
    obtain ⟨r, rfl⟩ := (inCode_iff' _ _).mp hw
    refine ⟨purposeIndex r.1.1, List.mem_finRange _, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact entryBranch_complete k s r
  · rintro ⟨i, _, hi⟩
    exact entryBranch_sound s _ (k, w) hi

end QromOT.BatchOT.Grouped.Lattice.FourWay
