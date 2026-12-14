import EchoOT.BatchOT.Global.M6HonestQPTSparse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-! # Canonical sparse read order from generated address lists -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6HonestQPTOrder

open EchoOT.BatchOTq Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params}

/-- Sort and deduplicate the generated addresses. Neither the domain nor the
range of the oracle is enumerated. -/
def canonical (xs : List P.Addr) : List P.Addr :=
  xs.dedup.mergeSort fun x y => decide (readRank x ≤ readRank y)

theorem canonical_correct (xs : List P.Addr) : canonical xs = readOrder xs.toFinset := by
  apply readOrder_unique
  · have hn : xs.dedup.Perm xs.toFinset.toList := by
      exact (List.perm_ext_iff_of_nodup (List.nodup_dedup xs) (Finset.nodup_toList _)).2 (by simp)
    exact (List.mergeSort_perm _ _).trans hn
  · have h := List.pairwise_mergeSort (le := fun x y : P.Addr => decide (readRank x ≤ readRank y))
      (fun a b c h g => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) xs.dedup
    simpa only [canonical, decide_eq_true_eq] using h

/-- Run the same sparse code directly from an implementation's generated
address lists, preserving the legacy canonical request order. -/
theorem readValue_generated {α : Type} (dflt : P.Table) (A : List P.Addr)
    (B : P.Table → List P.Addr) (f : P.Table → α) :
    ReceiverHonestProgram.readValue dflt A.toFinset (fun t => (B t).toFinset) f = (do
      let t ← ReceiverHonestProgram.cells (canonical A) dflt
      let u ← ReceiverHonestProgram.cells (canonical (B t)) t
      pure (f u)) := by
  simp only [ReceiverHonestProgram.readValue, canonical_correct]


def addrWord (x : P.Addr) : List Bool := List.ofFn (code P.Addr x)

theorem addrWord_injective : Function.Injective (addrWord (P := P)) :=
  List.ofFn_injective.comp (code P.Addr).injective

private theorem ofBits_eq (w : List Bool) : ofBits w = (BitVec.ofBoolListLE w).toNat := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [BitVec.ofBoolListLE, BitVec.toNat_concat]
    change Nat.bit b (ofBits w) = _
    rw [ih]
    cases b <;> simp [Nat.bit, Nat.mul_comm]

theorem rank_word (x : P.Addr) : ofBits (addrWord x) = readRank x := by
  rw [ofBits_eq]
  change _ = ((BitVec.ofBoolListLE (addrWord x)).cast List.length_ofFn).toNat
  rfl

def canonicalWords (xs : List (List Bool)) : List (List Bool) :=
  xs.dedup.mergeSort fun x y => decide (ofBits x ≤ ofBits y)

/-- Exact encoded request order on model addresses. -/
theorem word_order (xs : List P.Addr) :
    canonicalWords (xs.map addrWord) = (readOrder xs.toFinset).map addrWord := by
  let l := (readOrder xs.toFinset).map addrWord
  let d := (xs.map addrWord).dedup
  have hp : (canonicalWords (xs.map addrWord)).Perm d := List.mergeSort_perm _ _
  have hrl : (readOrder xs.toFinset).Nodup :=
    (readOrder_perm _).nodup_iff.mpr (Finset.nodup_toList _)
  have hm : d.Perm l := (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (hrl.map addrWord_injective)).2
    fun x => by
      simp only [List.mem_dedup, List.mem_map]
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact ⟨a,(readOrder_perm _).mem_iff.mpr (by simpa using ha),rfl⟩
      · rintro ⟨a,ha,rfl⟩
        exact ⟨a,by simpa using (readOrder_perm _).mem_iff.mp ha,rfl⟩
  apply List.Perm.eq_of_pairwise (le := fun x y => ofBits x ≤ ofBits y)
  · intro x y hx hy hxy hyx
    have hm' (u) (hu : u ∈ canonicalWords (xs.map addrWord)) :
        ∃ a : P.Addr, addrWord a = u := by
      have := (List.mem_dedup.mp (hp.mem_iff.mp hu))
      exact (List.mem_map.mp this).imp (fun _ h => h.2)
    obtain ⟨a,rfl⟩ := hm' x hx
    obtain ⟨b,rfl⟩ := hm' y (hp.mem_iff.mpr (hm.mem_iff.mpr hy))
    rw [rank_word, rank_word] at hxy hyx
    rw [readRank_injective (Nat.le_antisymm hxy hyx)]
  · have h := List.pairwise_mergeSort (le := fun a b : List Bool => decide (ofBits a ≤ ofBits b))
      (fun a b c h g => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) d
    simpa only [canonicalWords, decide_eq_true_eq, d] using h
  · apply List.pairwise_map.mpr
    simpa only [rank_word] using readOrder_sorted (P := P) xs.toFinset
  · exact hp.trans hm

/-- The full word sorter is uniform, with order comparison in binary. -/
theorem canonicalWords_ppt : ComputableInPolyTime canonicalWords (encList encBits) (encList encBits) := by
  have hd : ComputableInPolyTime (fun w : List (List Bool) => w.dedup)
      (encList encBits) (encList encBits) := dedup .id'
  have hc : ComputableInPolyTime (fun p : (List (List Bool) × List Bool) × List Bool =>
      decide (ofBits p.1.2 ≤ ofBits p.2))
      (encCapturedComparison (encList encBits) encBits) encBool :=
    ComputableInDegree.natLe.computableInPolyTime.comp
      ((bitsToNat.comp ((snd _ _).comp (fst _ _))).prod (bitsToNat.comp (snd _ _)))
  exact mergeSortWithInput hd hc (fun _ _ _ _ => Nat.le_trans) (fun _ _ _ => Nat.le_total _ _)

end EchoOT.BatchOT.Global.M6HonestQPTOrder
