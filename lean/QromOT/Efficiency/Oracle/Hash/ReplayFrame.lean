import QromOT.Efficiency.Oracle.Hash.NativeCompile
import QromOT.Efficiency.Execution.ReplayScan
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace QromOT.BatchOT.CertifiedHash
open Cslib Global SessionRouting Turing.MultiTapeTM ComputableInPolyTime

abbrev cacheRowsEncoding : List (List Bool × List Bool) ↪ List Bool :=
  encList (encProd encBits encBits)

private def splitRow (a : ℕ) (row : List Bool) : List Bool × List Bool :=
  ((row.drop 1).take a, row.drop (1 + a))

/-- Decode the same fixed-width replay frame used for sparse write traffic. Every
stored row remains in its original position; the final marker is excluded. -/
def parseReplayFrame (a b : ℕ) (frame : List Bool) : List (List Bool × List Bool) :=
  (BitString.listRows ((frame.length - 1) / (1 + a + b)) (1 + a + b) frame).map (splitRow a)

theorem polyTime_parseReplayFrame {A : Type} {enc : A ↪ List Bool}
    {a b : A → ℕ} {frame : A → List Bool}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hf : ComputableInPolyTime frame enc encBits) :
    ComputableInPolyTime (fun p => parseReplayFrame (a p) (b p) (frame p)) enc cacheRowsEncoding := by
  have hw : ComputableInPolyTime (fun p => 1 + a p + b p) enc encUnary := by polytime
  have hlen : ComputableInPolyTime (fun p => (frame p).length) enc encUnary := length_bits.comp hf
  have hn := unary_div' (left := fun p => (frame p).length - 1) (by polytime) hw
  have hrows := bitsRowsWithInput hn hw hf
  have hsplit :
      ComputableInPolyTime (fun p : A × List Bool => splitRow (a p.1) p.2)
        (encProd enc encBits) (encProd encBits encBits) := by
    unfold splitRow
    polytime
  exact mapWithInput hrows hsplit

private theorem parseReplayRows {a b : ℕ} (d : List (Word a × Word b)) :
    (BitString.listRows d.length (1 + a + b) (CertifiedReplay.frame d)).map (splitRow a) =
      d.map (fun x => (List.ofFn x.1, List.ofFn x.2)) := by
  induction d with
  | nil => rfl
  | cons r d ih =>
    obtain ⟨x, y⟩ := r
    have hf : CertifiedReplay.frame ((x,y) :: d) =
      (true :: (List.ofFn x ++ List.ofFn y)) ++ CertifiedReplay.frame d := by
      simp [CertifiedReplay.frame, List.append_assoc]
    rw [List.length_cons, hf, BitString.listRows_succ_append d.length _ (by simp; omega)]
    simp [splitRow, List.drop_append, Nat.add_comm 1 a]
    simpa only [Nat.add_comm 1 a] using ih

theorem parseReplayFrame_frame {a b : ℕ} (d : List (Word a × Word b)) :
    parseReplayFrame a b (CertifiedReplay.frame d) = d.map (fun x => (List.ofFn x.1, List.ofFn x.2)) := by
  unfold parseReplayFrame
  rw [CertifiedReplay.frame_length, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by omega)]
  exact parseReplayRows d

end QromOT.BatchOT.CertifiedHash
