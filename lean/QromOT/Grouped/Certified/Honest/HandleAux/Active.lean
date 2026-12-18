import QromOT.Grouped.Certified.Codes.WireReal
import QromOT.Efficiency.Honest.Frame

/-! # X2h: the active origin of a schedule, on words

A network activation of the honest machine reads the setup table at the origin
`active q` (`realL_net`). The fetcher index of the network branch therefore contains
`active q`, computed from the (normalized) schedule word.

`activeWord w` reads the two tag bits and the first payload bit of a schedule word
(`Wire.schedule`: tag `0` read, `1` deliver, `2` inject, then the party index bit):
`read i`, `deliver i` give `i`, `inject i _` gives `i + 1`.

* `activeWord_lift`: polynomial time inside any polynomial-time program;
* `activeWord_exact`: `activeWord (word (Wire.schedule k) q) = active q`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.HonestHandle
open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame (slice slice_lift)
open HonestQPTField (branch branch_lift)

/-- The active origin of a schedule word: tag bits `slice w 0 2`, party bit `slice w 2 1`. -/
def activeWord (w : List Bool) : Fin 2 :=
  if decide (slice w 0 2 = tagWord (2 : Fin 3)) then
    (if branch (slice w 2 1) then 0 else 1)
  else (if branch (slice w 2 1) then 1 else 0)

theorem activeWord_lift {α : Type} {input : α ↪ List Bool} {w : α → List Bool}
    (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun a => activeWord (w a)) input (encFinite (Fin 2)) := by
  have ht := decide_eq' (slice_lift hw (const 0) (const 2)) (const (tagWord (2 : Fin 3)))
  have hb := branch_lift (slice_lift hw (const 2) (const 1))
  exact ComputableInPolyTime.ite ht
    (ComputableInPolyTime.ite hb (const 0) (const 1))
    (ComputableInPolyTime.ite hb (const 1) (const 0))

private theorem active_of_prefix (t : List Bool) (b : Bool) (rest : List Bool)
    (ht : t.length = 2) :
    activeWord (t ++ b :: rest) =
      if decide (t = tagWord (2 : Fin 3)) then (if b then 0 else 1) else (if b then 1 else 0) := by
  have h1 : slice (t ++ b :: rest) 0 2 = t := by
    simp [slice, ← ht]
  have h2 : slice (t ++ b :: rest) 2 1 = [b] := by
    simp [slice, ← ht]
  simp only [activeWord, h1, h2]
  rfl

private theorem partyIndex_word (i : Fin 2) : word partyIndex i = [decide (i = 1)] := by
  fin_cases i <;> decide

/-- **Exactness**: on a schedule word, `activeWord` is the active origin. -/
theorem activeWord_exact (k : ℕ) (q : (shape k).Schedule) :
    activeWord (word (Wire.schedule k) q) = active q := by
  have ht : ∀ j : Fin 3, (tagWord j).length = 2 := by decide
  cases q with
  | read i =>
    rw [Wire.schedule, Wire.word_transfer]
    change activeWord (word (BitCode.tagged (Wire.scheduleFields k)) ⟨0, i⟩) = _
    rw [word_tagged (A := fun k => Wire.scheduleFields k) k 0 i]
    change activeWord (tagWord (0 : Fin 3) ++ word partyIndex i ++ _) = _
    rw [partyIndex_word]
    simp only [List.append_assoc, List.cons_append]
    rw [active_of_prefix _ _ _ (ht 0)]
    fin_cases i <;> rfl
  | deliver i =>
    rw [Wire.schedule, Wire.word_transfer]
    change activeWord (word (BitCode.tagged (Wire.scheduleFields k)) ⟨1, i⟩) = _
    rw [word_tagged (A := fun k => Wire.scheduleFields k) k 1 i]
    change activeWord (tagWord (1 : Fin 3) ++ word partyIndex i ++ _) = _
    rw [partyIndex_word]
    simp only [List.append_assoc, List.cons_append]
    rw [active_of_prefix _ _ _ (ht 1)]
    fin_cases i <;> rfl
  | inject i m =>
    rw [Wire.schedule, Wire.word_transfer]
    change activeWord (word (BitCode.tagged (Wire.scheduleFields k)) ⟨2, (i, m)⟩) = _
    rw [word_tagged (A := fun k => Wire.scheduleFields k) k 2 (i, m)]
    change activeWord (tagWord (2 : Fin 3) ++ word (partyIndex.prod (Wire.message k)) (i, m) ++ _) = _
    rw [word_prod, partyIndex_word]
    simp only [List.append_assoc, List.cons_append]
    rw [active_of_prefix _ _ _ (ht 2)]
    fin_cases i <;> rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay.HonestHandle
