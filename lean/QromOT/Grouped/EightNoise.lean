import QromOT.Grouped.EightPhysical

/-! # Integer lifts for the one-head decoder

A rounded head has an integral lift of the unrounded product and a
separate rounding residual. The residual is expressed using the centered
coin and an affine permutation of the public offset. -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH
open Cslib Finset Fallback Soft169.Decoder
open QromOT.BatchOT.Grouped.Eight.Ring
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 2600

def reduce (u : ZRing) : R := Negacyclic.ofCoeffs fun i => ↑(u.coeffs i)

theorem reduce_mul (a b : ZRing) : reduce (a * b) = reduce a * reduce b := by
  apply Negacyclic.coeffs_injective
  funext i
  change ((negacyclicMul a.coeffs b.coeffs i : ℤ) : ZMod q) =
    negacyclicMul (fun j => (a.coeffs j : ZMod q)) (fun j => (b.coeffs j : ZMod q)) i
  simp only [negacyclicMul, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [rotMatrix,Matrix.of_apply]
  split <;> simp

theorem reduce_add (a b : ZRing) : reduce (a+b) = reduce a + reduce b := by
  apply Negacyclic.coeffs_injective
  funext i
  exact Int.cast_add (R := ZMod q) (a.coeffs i) (b.coeffs i)

theorem reduce_centered (u : R) : reduce (centered u) = u := by
  apply Negacyclic.coeffs_injective
  funext i
  change ((if (u.coeffs i).val ≤ 10806 then ((u.coeffs i).val : ℤ)
    else (u.coeffs i).val - 21613 : ℤ) : ZMod q) = u.coeffs i
  split <;> push_cast <;> simp [show (21613 : ZMod q) = 0 from by decide]

def signedTape (r : Tapes) (k : Fin 3) : ZRing :=
  Negacyclic.ofCoeffs fun i =>
    let d := r (finProdFinEquiv (k,i))
    (d.1.val : ℤ) - d.2.val

theorem reduce_tape (r : Tapes) (k : Fin 3) : reduce (signedTape r k) = triples r k := by
  apply Negacyclic.coeffs_injective
  funext i
  let d := r (finProdFinEquiv (k,i))
  change (((d.1.val : ℤ) - d.2.val : ℤ) : ZMod q) = Tape.modQ (Tape.diff d)
  rw [Tape.residue,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]

def residue {M : ℕ} (x : ZMod q) (j : Fin M) : ZMod q :=
  M * x + j.val - ↑(M / 2 : ℕ) + 10806

def err {M : ℕ} (v : ZMod q) (j : Fin M) : ℤ :=
  (j.val : ℤ) - ↑(M / 2 : ℕ) + 10806 - v.val

theorem rounded {M : ℕ} [NeZero M] (x : ZMod q) (j : Fin M) :
    ∃ t : ℤ, 21613 * (Rounding.Q M x j).val =
      (M : ℤ) * x.val + err (residue x j) j + M * (21613 * t) := by
  let a : ℤ := M * (x.val : ℤ) + ((j.val : ℤ) - ↑(M / 2 : ℕ)) + 10806
  have e : residue x j = (a : ZMod q) := by
    simp only [residue,a,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_natCast,
      Int.cast_ofNat,ZMod.natCast_zmod_val, sub_eq_add_neg,add_assoc]
  have m : Rounding.Q M x j = ((a / 21613 : ℤ) : ZMod M) := rfl
  have ex : ((((Rounding.Q M x j).val : ℤ) : ZMod M)) = ((a / 21613 : ℤ) : ZMod M) := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,m]
  obtain ⟨t,ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp ex.symm
  refine ⟨t,?_⟩
  rw [err,e,ZMod.val_intCast]
  have hd := Int.emod_add_mul_ediv a 21613
  change _ = _ + (_ + _ - a % 21613) + _
  unfold a at *
  linarith

abbrev Residues := Fin 512 → ZMod q

def headErr (v : Residues) (r : Noise) : ZRing :=
  Negacyclic.ofCoeffs fun i => 2 * err (v i) (r i)

def leftOver (x o : R) (r : Noise) : Residues :=
  fun i => residue ((x+o).coeffs i) (r i)

theorem lifted (x o : R) (r : Noise) :
    ∃ u : ZRing, reduce u = x ∧
      undo (Rounding.Qvec 154 (x+o).coeffs r) o =
        (308:ℤ) • u + headErr (leftOver x o r) r := by
  choose f hf using fun i => rounded ((x+o).coeffs i) (r i)
  let u : ZRing := Negacyclic.ofCoeffs fun i =>
    ((x+o).coeffs i).val + (21613:ℤ) * f i - (o.coeffs i).val
  refine ⟨u,?_,?_⟩
  · apply Negacyclic.coeffs_injective
    funext i
    change ((((x+o).coeffs i).val + (21613:ℤ) * f i - (o.coeffs i).val : ℤ) : ZMod q) =
      x.coeffs i
    push_cast
    simp [show (21613:ZMod q) = 0 by decide]
  · apply Negacyclic.coeffs_injective
    funext i
    have h := hf i
    change 2 * 21613 * ((Rounding.Q 154 ((x+o).coeffs i) (r i)).val : ℤ) -
      308 * (o.coeffs i).val = 308 * (((x+o).coeffs i).val + (21613:ℤ) * f i - (o.coeffs i).val) +
        2 * err (residue ((x+o).coeffs i) (r i)) (r i)
    norm_num only [Nat.cast_ofNat] at h
    linarith

end QromOT.BatchOT.Grouped.Eight.BCH
