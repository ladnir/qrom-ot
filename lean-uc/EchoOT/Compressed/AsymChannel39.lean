import EchoOT.Compressed.AsymSplit39
import EchoOT.Compressed.AsymUniversal39

/-! # Conditioning on the full public head and translating the two message tails -/

noncomputable section
namespace EchoOT.BatchOT.FS.Growing38.Regev
open Finset
open Kernel (raw coin setup)
open Asym.Narrow.Overlay.Sender.Delivery (branchBit bitBranch)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

/-- A subset determines the complete head of its encrypted bit. -/
def observe (k : ℕ) (A : Bits (aSize k)) (x : Sel k) : Obs k :=
  fun j => ∑ i : Fin (samples k), (entry k A i.val j.val : Res k) * ((x i).val : Res k)

variable (k : ℕ)

private theorem blocks_inj {t d m : ℕ} (ht : 0 < t) (hd : d = m * t) (u v : Bits d)
    (e : ∀ i : Fin m, (atWord (raw u) t i.val : ZMod (2^t)) =
      (atWord (raw v) t i.val : ZMod (2^t))) : u = v := by
  subst d
  exact (blocks m t ht).injective (funext e)

def readHead (u : Head k) (b : Bool) : Vec k (Obs k) :=
  fun j i => (atWord (raw u) (width k) (slot k b j.val * n k + i.val) : Res k)

theorem readHead_inj : Function.Injective (readHead k) := by
  intro u v e
  have hs : uSize k = 2 * label k * n k * width k := by unfold uSize vSize; ring
  apply blocks_inj (positive k) hs
  intro p
  obtain ⟨b,j,i,h⟩ := slot_cover k _ _ (Nat.succ_pos k) p.isLt
  rw [h]
  exact congrFun (congrFun (congrFun e b) j) i

variable (A : Bits (aSize k)) (z : Bits (ecSize k))

theorem head_observe (b : Bool) :
    readHead k (scheme.head k A z) b = observe k A ∘ tape k z b := by
  funext j i
  unfold readHead
  rw [head_at _ _ _ _ _ _ i.isLt]
  change ((_ % 2 ^ width k : ℕ) : ZMod (2 ^ width k)) = _
  rw [ZMod.natCast_mod,← Fin.sum_univ_eq_sum_range]
  simp only [Nat.cast_sum,Nat.cast_mul,selection_eq,Function.comp_apply,observe]

/-- Reassemble exactly the public head. Values off the image do not matter. -/
def assemble (u v : Vec k (Obs k)) : Head k :=
  Function.invFun (readHead k) (fun b => bif b then v else u)

theorem assemble_eq :
    assemble k (observe k A ∘ tape k z false) (observe k A ∘ tape k z true) = scheme.head k A z := by
  rw [← head_observe,← head_observe]
  unfold assemble
  have e (v : Bool → Vec k (Obs k)) : (fun b => bif b then v true else v false) = v := by
    funext b; cases b <;> rfl
  rw [e]
  exact Function.leftInverse_invFun (readHead_inj k) _

/-- For a fixed label the map from the subset sums to serialized tail bits
is a permutation, including when the test knows the label. -/
def translated (l : Bits (label k)) : Vec k (Res k) ≃ Tail k :=
  (Equiv.addRight (fun j => (((l j).val * (2 ^ width k / 2) : ℕ) : Res k))).trans
    (blocks (label k) (width k) (positive k)).symm

theorem translate_eq (b : ZMod 2) (K : Bits (keySize k)) (l : Bits (label k)) :
    translated k l (hash k K ∘ tape k z (branchBit b)) = scheme.body k b K l z := by
  apply (blocks (label k) (width k) (positive k)).injective
  refine ((blocks (label k) (width k) (positive k)).apply_symm_apply
    (fun j => hash k K (tape k z (branchBit b) j) +
      (((l j).val * (2 ^ width k / 2) : ℕ) : Res k))).trans ?_
  funext j
  change _ = (atWord (raw (scheme.body k b K l z)) (width k) j.val : ZMod (2 ^ width k))
  rw [body_at,ZMod.natCast_mod]
  unfold tailValue
  rw [← Fin.sum_univ_eq_sum_range,atBit_raw]
  simp only [hash,selection_eq,
    Nat.cast_add,Nat.cast_mul,Nat.cast_sum]

end EchoOT.BatchOT.FS.Growing38.Regev
