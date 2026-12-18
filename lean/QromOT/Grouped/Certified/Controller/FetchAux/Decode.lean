import QromOT.Grouped.Certified.Compile.Core

/-! # X3r: decoding the answer register of a coherent read, by purpose

A fetch word (`fetchWord k x`, `Compile/Core.lean`) starts with the purpose tag of `x`
(`fetchWord_eq`). The value word of the read is the prefix of the measured answer register of
width `(answerCode k d).width` (`encoding_decode_word`, D0b). On an arbitrary word the width is
selected by the tag among the twelve purposes (default `0`):

* `widthOf k w`, `ansDecode k w y := y.take (widthOf k w)`;
* `widthOf_fetchWord`: on a fetch word of purpose `d` it is `(answerCode k d).width`;
* `ansDecode_decode`: on a fetch word, `ansDecode` of the answer register is the value word of
  `(encoding k).decode x` (the word form of `E.decode`, for every register);
* `widthOf_ppt`, `ansDecode_ppt`: polynomial time, uniformly in `k`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.SimFetch
open Cslib Cslib.Crypto.Protocols.UC.Quantum Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT.Grouped.Shape FS.Growing Certified
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (tagWord)

/-- The answer-code width selected by the tag of `w` among the tags in `l` (default `0`). -/
def widthIn (l : List (Fin 12)) (k : ℕ) (w : List Bool) : ℕ :=
  l.foldr (fun i r => if w.take (BitCode.tagWidth 12) = tagWord i then
    (answerCode k (purposeIndex.symm i)).width else r) 0

/-- The answer-code width selected by the purpose tag of `w`. -/
abbrev widthOf (k : ℕ) (w : List Bool) : ℕ := widthIn (List.finRange 12) k w

/-- The value word read off an answer register `y` for the fetch word `w`. -/
def ansDecode (k : ℕ) (w y : List Bool) : List Bool := y.take (widthOf k w)

theorem tagWord_inj {i j : Fin 12} (h : tagWord i = tagWord j) : i = j := by
  have h' : tagWord (purposeIndex (purposeIndex.symm i)) =
      tagWord (purposeIndex (purposeIndex.symm j)) := by
    simpa only [Equiv.apply_symm_apply] using h
  exact purposeIndex.symm.injective (tagWord_injective h')

theorem widthIn_tag (k : ℕ) (w : List Bool) (i : Fin 12)
    (hw : w.take (BitCode.tagWidth 12) = tagWord i) :
    ∀ l : List (Fin 12), i ∈ l → widthIn l k w = (answerCode k (purposeIndex.symm i)).width
  | [], h => absurd h List.not_mem_nil
  | j :: l, h => by
    rw [widthIn, List.foldr_cons]
    by_cases hj : w.take (BitCode.tagWidth 12) = tagWord j
    · rw [ite_eq_left hj, tagWord_inj (hw.symm.trans hj)]
    · rw [ite_eq_right hj]
      have hne : i ≠ j := fun e => hj (e ▸ hw)
      exact widthIn_tag k w i hw l ((List.mem_cons.mp h).resolve_left hne)

theorem take_fetchWord (k : ℕ) (d : Purpose) (x : (shape k).Input d) :
    (fetchWord k ⟨d, x⟩).take (BitCode.tagWidth 12) = tagWord (purposeIndex d) := by
  rw [fetchWord_eq, List.append_assoc, ← length_tagWord (purposeIndex d)]
  exact List.take_left

/-- On a fetch word of purpose `d`, the selected width is the width of the answer code. -/
theorem widthOf_fetchWord (k : ℕ) (d : Purpose) (x : (shape k).Input d) :
    widthOf k (fetchWord k ⟨d, x⟩) = (answerCode k d).width := by
  rw [widthOf, widthIn_tag k _ (purposeIndex d) (take_fetchWord k d x) _ (List.mem_finRange _),
    Equiv.symm_apply_apply]

/-- **Word form of the decoder**: on a fetch word, `ansDecode` of any answer register is the
value word of its decoded value. -/
theorem ansDecode_decode {Sid : Type} [Global.Session Sid] (k : ℕ) (x : (shape k).Address)
    (y : Fin (encoding (Sid := Sid) k).width → Bool) :
    ansDecode k (fetchWord k x) (List.ofFn y) =
      valueWord k x ((encoding (Sid := Sid) k).decode x y) := by
  obtain ⟨d, x⟩ := x
  rw [ansDecode, widthOf_fetchWord, valueWord, encoding_decode_word]
  rfl

/-! ### Polynomial time -/

theorem widthIn_ppt (l : List (Fin 12)) :
    ComputableInPolyTime (fun a : ℕ × List Bool => widthIn l a.1 a.2)
      (encProd encUnary encBits) encUnary := by
  induction l with
  | nil => exact const 0
  | cons i l ih =>
    have hkey : ComputableInPolyTime (fun a : ℕ × List Bool => a.2.take (BitCode.tagWidth 12))
        (encProd encUnary encBits) encBits :=
      bitsTakeWithInput (snd encUnary encBits) (const _)
    have hb : ComputableInPolyTime
        (fun a : ℕ × List Bool => (answerCode a.1 (purposeIndex.symm i)).width)
        (encProd encUnary encBits) encUnary :=
      (answerWidth (purposeIndex.symm i)).comp (fst encUnary encBits)
    simpa only [widthIn, List.foldr_cons, decide_eq_true_eq] using
      (hkey.decide_eq' (const (tagWord i))).ite hb ih

theorem widthOf_ppt :
    ComputableInPolyTime (fun a : ℕ × List Bool => widthOf a.1 a.2)
      (encProd encUnary encBits) encUnary :=
  widthIn_ppt _

/-- The decoder is polynomial time, uniformly in the parameter. -/
theorem ansDecode_ppt :
    ComputableInPolyTime (fun a : ℕ × List Bool × List Bool => ansDecode a.1 a.2.1 a.2.2)
      (encProd encUnary (encProd encBits encBits)) encBits := by
  have hw := widthOf_ppt.comp ((fst encUnary (encProd encBits encBits)).prod
    ((fst encBits encBits).comp (snd encUnary (encProd encBits encBits))))
  exact bitsTakeWithInput ((snd encBits encBits).comp (snd encUnary (encProd encBits encBits))) hw

end QromOT.BatchOT.Grouped.Lattice.FourWay.SimFetch
