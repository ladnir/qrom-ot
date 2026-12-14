import QromOT.Efficiency.Oracle.Hash.ReplayFrame

namespace QromOT.BatchOT.CertifiedHash
open Cslib Global SessionRouting Turing.MultiTapeTM ComputableInPolyTime

/-- Scan the sparse cache in the same first-match order as the replay machine,
then XOR just that row's correction into the base answer. -/
def overlayEval (a b : ℕ) (frame addr base : List Bool) : List Bool :=
  BitString.listXor b [((parseReplayFrame a b frame).lookup addr).getD [], base]

theorem polyTime_overlayEval {A : Type} {enc : A ↪ List Bool}
    {a b : A → ℕ} {frame addr base : A → List Bool}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hf : ComputableInPolyTime frame enc encBits)
    (hx : ComputableInPolyTime addr enc encBits)
    (hy : ComputableInPolyTime base enc encBits) :
    ComputableInPolyTime (fun p => overlayEval (a p) (b p) (frame p) (addr p) (base p)) enc encBits := by
  unfold overlayEval
  have hc := listLookup_with (polyTime_parseReplayFrame ha hb hf) hx
  have hd := optionGetDWithInput hc (const [])
  exact bitsXorWithInput hb (by polytime)

private theorem lookup_framed {a b : ℕ} (d : List (Word a × Word b)) (x : Word a) :
    (parseReplayFrame a b (CertifiedReplay.frame d)).lookup (List.ofFn x) =
      (d.lookup x).map List.ofFn := by
  rw [parseReplayFrame_frame]
  induction d with
  | nil => rfl
  | cons r d ih =>
    obtain ⟨y,v⟩ := r
    have he : (List.ofFn x == List.ofFn y) = (x == y) := by
      by_cases hxy : x = y
      · subst y
        simp
      · have hword : List.ofFn x ≠ List.ofFn y := by
          intro h
          apply hxy
          simpa only [BitString.ofList_ofFn] using congrArg (BitString.ofList a) h
        rw [beq_eq_false_iff_ne.mpr hxy, beq_eq_false_iff_ne.mpr hword]
    simp only [List.map_cons, List.lookup, he]
    cases (x == y) <;> simp [ih]

/-- The full encoded scan agrees with the actual replay correction on any cache.
This includes duplicate writes and explicit zero corrections. -/
theorem overlayEval_frame {a b : ℕ} (d : List (Word a × Word b))
    (x : Word a) (base : List Bool) :
    BitString.ofList b (overlayEval a b (CertifiedReplay.frame d) (List.ofFn x) base) =
      (d.lookup x).getD 0 + BitString.ofList b base := by
  unfold overlayEval
  rw [BitString.ofList_listXor_pair, lookup_framed]
  cases h : d.lookup x with
  | none => rfl
  | some v => simp [BitString.ofList_ofFn]

end QromOT.BatchOT.CertifiedHash
