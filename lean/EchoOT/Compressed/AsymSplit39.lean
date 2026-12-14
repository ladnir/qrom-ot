import EchoOT.Compressed.AsymCorrect38
import EchoOT.Compressed.AsymStat38

/-! # Splitting the serialized randomness into independent binary subsets -/

noncomputable section
namespace EchoOT.BatchOT.FS.Growing38.Regev
open Finset
open Kernel (raw coin setup)
open Asym.Narrow.Overlay.Sender.Delivery (branchBit bitBranch)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

abbrev Sel (k : ℕ) := Bits (samples k)
abbrev Vec (k : ℕ) (X : Type) := Fin (label k) → X
abbrev Rand (k : ℕ) := Vec k (Sel k)
abbrev Res (k : ℕ) := ZMod (2 ^ width k)
abbrev Obs (k : ℕ) := Fin (n k) → Res k

variable (k : ℕ)

theorem slot_cover (d p : ℕ) (hd : 0 < d) (hp : p < 2 * label k * d) :
    ∃ (b : Bool) (j : Fin (label k)) (i : Fin d), p = slot k b j.val * d + i.val := by
  have h := (Nat.div_lt_iff_lt_mul hd).mpr hp
  have eq := (Nat.div_add_mod p d).symm
  rw [Nat.mul_comm d] at eq
  by_cases h0 : p / d < label k
  · exact ⟨false,⟨_,h0⟩,⟨_,Nat.mod_lt _ hd⟩,by simpa [slot] using eq⟩
  · refine ⟨true,⟨p/d - label k, by omega⟩,⟨p%d,Nat.mod_lt _ hd⟩,?_⟩
    simpa [slot,Nat.add_sub_of_le (le_of_not_gt h0)] using eq

def loc (b : Bool) (j : Fin (label k)) (i : Fin (samples k)) : Fin (ecSize k) :=
  ⟨slot k b j.val * samples k + i.val, by
    calc
      _ < (slot k b j.val + 1) * samples k := by rw [Nat.succ_mul]; omega
      _ ≤ 2 * label k * samples k := Nat.mul_le_mul_right _ (slot_lt k b j)⟩

def tape (z : Bits (ecSize k)) (b : Bool) : Rand k :=
  fun j i => z (loc k b j i)

theorem selection_eq (z : Bits (ecSize k)) (b : Bool) (j : Fin (label k)) (i : Fin (samples k)) :
    selection k z (slot k b j.val) i.val = (tape k z b j i).val := by
  unfold selection
  rw [atBit_coin]
  exact atBit_raw z (loc k b j i)

def split : Bits (ecSize k) ≃ Rand k × Rand k :=
  Equiv.ofBijective (fun z => (tape k z false,tape k z true)) <| by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro x y e
      funext p
      have hp : 0 < samples k := by unfold samples; omega
      obtain ⟨b,j,i,h⟩ := slot_cover k _ _ hp p.isLt
      have ep : p = loc k b j i := Fin.ext h
      rw [ep]
      cases b
      · exact congrFun (congrFun (congrArg Prod.fst e) j) i
      · exact congrFun (congrFun (congrArg Prod.snd e) j) i
    · rw [bits_card,Fintype.card_prod]
      have c : Fintype.card (Rand k) = (2 ^ samples k) ^ label k := by
        unfold Rand Vec Sel
        rw [Fintype.card_fun, Fintype.card_fin, bits_card]
      rw [c,← pow_mul,← pow_add,ecSize]
      congr 1
      ring

end EchoOT.BatchOT.FS.Growing38.Regev
