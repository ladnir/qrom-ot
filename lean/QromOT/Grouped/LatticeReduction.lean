import QromOT.Grouped.LatticeSound
import QromOT.Grouped.Decryption

/-! # Instantiating the grouped reduction -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice
open Cslib Cslib.Crypto QromOT.BatchOTq
open FS.Growing FS.Growing.Regev
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open Shape Shape.Encoding
variable (k : ℕ)

def dimensions (hk : 2 ≤ k) : Dimensions (shape k) (valid k) k where
  bits := patterns k
  shapes := by
    change Fintype.card (Bits (2*k) × (Fin (n k) → Layout.Digit → Fin 2 →
      Bits (label k))) ≤ 2 ^ patterns k
    simp only [Layout.Digit,Bits,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      ZMod.card,patterns,pow_add,pow_mul]
    exact le_rfl
  seeds := by
    change Fintype.card (Bits (digestSize k)) = _
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]; rfl
  digests := by
    change Fintype.card (BitVec (digestSize k)) = _
    rw [Fintype.card_congr (bitVecEquiv (digestSize k)), Fintype.card_fun,
      Fintype.card_fin,Fintype.card_bool]; rfl
  tweaks := by
    change 2^(k+5) * (Fintype.card (Fin (n k)) * Nat.choose (2 ^ Fintype.card (Fin 2)) 2) ≤
      Fintype.card (LinearMap.ker (proj k))
    rw [← Fintype.card_congr (tweakEquiv k)]
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
      FS.Growing.tail,pow_add (2:ℕ) (k+5)]
    exact Nat.mul_le_mul_left _ (room k hk)
  checks := by
    change count k ≤ count k - 2*(1-1)
    simp

theorem decoding : PublicRun.decodingError (enc k) (key k) (shape k) ≤ 0 :=
  Decoding.decoding_bound (S := shape k) (enc k) (key k) (enc_law k) (key_law k)
    (valid k) (fun _ _ _ _ _ _ => rfl)

theorem reduction (hk : 2 ≤ k) {Sid : Type} [Fintype Sid] [DecidableEq Sid]
    (E : (shape k).Encoding Sid) (sid : Sid) :
    E.Reduction sid (enc k) (key k) (rowBound k) (n k) k :=
  four_reduction sid (enc k) (key k) (rowBound k)
    (enc_law k) (both_tails k) (valid k) (index k) (padEquiv k) (groupEnum k) (checkEnum k) E (dimensions k hk)

end QromOT.BatchOT.Grouped.Lattice
