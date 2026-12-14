import QromOT.Efficiency.Sampling.Lookup
import QromOT.Efficiency.Execution.OneReadImpl

/-! # Parsing the independent descriptor tape -/
namespace QromOT.BatchOT.CertifiedHash
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (undelimit dropDelimited undelimit_delimit_append dropDelimited_delimit_append)
open Global.CertifiedPrefix

def queryOfBits (w : List Bool) : QueryData :=
  let widths := undelimit w
  let words := dropDelimited w
  (((undelimit widths).length,(dropDelimited widths).length),
    (undelimit words,frames (dropDelimited words)))

theorem queryOfBits_ppt : ComputableInPolyTime queryOfBits encBits queryEncoding := by
  unfold queryOfBits queryEncoding
  exact ((length_bits.comp (ComputableInPolyTime.undelimit.comp ComputableInPolyTime.undelimit)).prod
    (length_bits.comp (ComputableInPolyTime.dropDelimited.comp ComputableInPolyTime.undelimit))).prod
    ((ComputableInPolyTime.undelimit.comp ComputableInPolyTime.dropDelimited).prod
      (computableInPolyTime_frames.comp (ComputableInPolyTime.dropDelimited.comp
        ComputableInPolyTime.dropDelimited)))

theorem queryOfBits_eq (x : QueryData) : queryOfBits (queryEncoding x) = x := by
  rcases x with ⟨⟨a,b⟩,m,c⟩
  simp only [queryEncoding,queryOfBits,encProd_apply,undelimit_delimit_append,
    dropDelimited_delimit_append,frames_encList,encBits_apply,encUnary_apply,
    List.length_replicate]
  rw [show (⇑encBits : List Bool → List Bool) = id from rfl,List.map_id]

def parseBank (w : List Bool) : List QueryData := (frames w).map queryOfBits

theorem parseBank_ppt : ComputableInPolyTime parseBank encBits (encList queryEncoding) :=
  mapWithInput (f := fun _ => queryOfBits) computableInPolyTime_frames
    (queryOfBits_ppt.comp (snd _ _))

@[simp] theorem parseBank_eq (xs : List QueryData) :
    parseBank (encList queryEncoding xs) = xs := by
  rw [parseBank,frames_encList,List.map_map]
  rw [show queryOfBits ∘ queryEncoding = id from funext queryOfBits_eq,List.map_id]

def bankInput (w : List Bool) := parseBank (undelimit (dropDelimited w))

theorem bankInput_ppt : ComputableInPolyTime bankInput encBits (encList queryEncoding) :=
  parseBank_ppt.comp (ComputableInPolyTime.undelimit.comp ComputableInPolyTime.dropDelimited)

@[simp] theorem bankInput_eq (x z : List Bool) (xs : List QueryData) :
    bankInput (pack x (pack (encList queryEncoding xs) z)) = xs := by
  simp only [bankInput,pack,encProd_apply,encBits_apply,dropDelimited_delimit_append,
    undelimit_delimit_append,parseBank_eq]

end QromOT.BatchOT.CertifiedHash
