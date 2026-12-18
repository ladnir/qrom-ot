import QromOT.Grouped.Certified.Compile.Core

/-! # X2r: the answer width selected by the tag of a fetch word

A fetch word `fetchWord k ⟨d, x⟩` starts with the purpose tag `tagWord (purposeIndex d)`
(`fetchWord_eq`). `fetchWidth (k, w)` reads the tag of an arbitrary word `w` and returns the
width of the answer code of the tagged purpose (`0` on an unknown tag):

* `fetchWidth_ppt`: polynomial time on `(k, w)` (a chain of twelve tag comparisons);
* `fetchWidth_fetch`: on a fetch word it is `(answerCode k d).width`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing Certified
open Global Global.CertifiedPartyUniform Global.CertifiedNetworkPorts

/-- All purposes, in tag order. -/
def allPurposes : List Purpose := (List.finRange 12).map purposeIndex.symm

theorem mem_allPurposes (d : Purpose) : d ∈ allPurposes :=
  List.mem_map.mpr ⟨purposeIndex d, List.mem_finRange _, purposeIndex.symm_apply_apply d⟩

/-- The answer width of the first purpose in `l` whose tag starts the word, else `0`. -/
def widthSel : List Purpose → SizedWord → ℕ
  | [], _ => 0
  | d :: l, p =>
    if p.2.take (BitCode.tagWidth 12) = tagWord (purposeIndex d) then (answerCode p.1 d).width
    else widthSel l p

/-- **The answer width selected by the tag** of a word. -/
def fetchWidth (p : SizedWord) : ℕ := widthSel allPurposes p

theorem widthSel_ppt (l : List Purpose) :
    ComputableInPolyTime (widthSel l) encSizedWord encUnary := by
  have hk : ComputableInPolyTime (Prod.fst : SizedWord → ℕ) encSizedWord encUnary :=
    ComputableInPolyTime.fst _ _
  have hw : ComputableInPolyTime (Prod.snd : SizedWord → List Bool) encSizedWord encBits :=
    ComputableInPolyTime.snd _ _
  have ht : ComputableInPolyTime (fun p : SizedWord => p.2.take (BitCode.tagWidth 12))
      encSizedWord encBits :=
    ComputableInPolyTime.bitsTakeWithInput hw (ComputableInPolyTime.const _)
  induction l with
  | nil => exact ComputableInPolyTime.const 0
  | cons d l ih =>
    exact ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' ht (ComputableInPolyTime.const _))
      ((answerWidth d).comp hk) ih

theorem fetchWidth_ppt : ComputableInPolyTime fetchWidth encSizedWord encUnary :=
  widthSel_ppt allPurposes

/-- The tag of a fetch word. -/
theorem fetchWord_tag (k : ℕ) (d : Purpose) (x : (shape k).Input d) :
    (fetchWord k ⟨d, x⟩).take (BitCode.tagWidth 12) = tagWord (purposeIndex d) := by
  rw [fetchWord_eq, List.append_assoc, ← length_tagWord (purposeIndex d)]
  simp

theorem widthSel_fetch (k : ℕ) (d : Purpose) (x : (shape k).Input d) :
    ∀ l : List Purpose, d ∈ l → widthSel l (k, fetchWord k ⟨d, x⟩) = (answerCode k d).width
  | [], h => absurd h List.not_mem_nil
  | e :: l, h => by
    rw [widthSel]
    dsimp only
    rw [fetchWord_tag]
    by_cases he : tagWord (purposeIndex d) = tagWord (purposeIndex e)
    · obtain rfl := tagWord_injective he
      simp only [↓reduceIte]
    · simp only [he, ↓reduceIte]
      have hne : d ≠ e := fun h' => he (h' ▸ rfl)
      exact widthSel_fetch k d x l (List.mem_of_ne_of_mem hne h)

/-- **On a fetch word the selected width is the answer width of its purpose.** -/
theorem fetchWidth_fetch (k : ℕ) (d : Purpose) (x : (shape k).Input d) :
    fetchWidth (k, fetchWord k ⟨d, x⟩) = (answerCode k d).width :=
  widthSel_fetch k d x allPurposes (mem_allPurposes d)

end QromOT.BatchOT.Grouped.Lattice.FourWay
