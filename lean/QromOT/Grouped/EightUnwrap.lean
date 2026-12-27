import QromOT.Grouped.EightCancel

/-! # A pointwise bound by the unsorted errors of the selected branch -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH
open Cslib Finset Fallback Soft169.Decoder
open QromOT.BatchOT.Grouped.Eight.Ring
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 2600

def tailErr (v : FieldVector) (j : Jitter) (i : Pos) := 77 * err (v i) (j i)

def magnitude (f : ZRing) (v : FieldVector) (j : Jitter) (i : Pos) :=
  4 * (f.coeffs (Fin.castLE (by decide) i) - tailErr v j i).natAbs

theorem mod_near (v : ZMod 2) (x k y : ℤ)
    (h : y = half * (v.val : ℤ) + x + 2 * (half : ℤ) * k) :
    loss modulus (reliability half (y % (2 * (half : ℤ))).toNat)
      (hardBit half (y % (2 * (half : ℤ))).toNat) (decide (v ≠ 0)) ≤ 4 * x.natAbs := by
  have hp : 0 < 2 * (half : ℤ) := by decide
  have h0 := Int.emod_nonneg y hp.ne'
  have h1 := Int.emod_lt_of_pos y hp
  have hz : (y % (2 * (half : ℤ))).toNat < 2 * half := by omega
  rw [modulus,loss_circleDist _ _ hz.le]
  refine Nat.mul_le_mul_left 4 (circle_bound _ _ x (k - y / (2 * (half : ℤ))) hz ?_)
  rw [Int.toNat_of_nonneg h0, Int.emod_def]
  linarith

def tailResidues (x : FieldVector) (j : Jitter) : FieldVector :=
  fun i => residue (x i) (j i)

theorem weight_bound (o s : R × R) (u : Head) (d x : FieldVector) (j : Jitter)
    (w f : ZRing) (hx : x = low (reduce w) + d)
    (he : predictor o s u = (308:ℤ) • w + f) (i : Pos) :
    let b := Rounding.Qvec 4 x j
    let z := coordinates o s u (carry b) d
    loss modulus (reliability half (z i)) (hardBit half (z i)) (word (msg b) i) ≤
      magnitude f (tailResidues x j) j i := by
  let b := Rounding.Qvec 4 x j
  let k := Fin.castLE (by decide : 308 ≤ 512) i
  let v := encode (msg b) (position i)
  have ha : x i = (w.coeffs k : ZMod q) + d i := congrFun hx i
  obtain ⟨l,hl⟩ := tail_arith (x i) (d i) (j i) (w.coeffs k) v ha
  have hr : rest (carry b) i = (digitBits (b i)).2 + v := carry_bit b i
  have hb : (carry b).1 i = (digitBits (b i)).1 := rfl
  have hw : (predictor o s u).coeffs k = 308 * w.coeffs k + f.coeffs k := by rw [he]; rfl
  dsimp only [coordinates]
  refine mod_near v (f.coeffs k - tailErr (tailResidues x j) j i) l _ ?_
  rw [hb,hr,hw]
  change 308 * w.coeffs k + f.coeffs k + 308 * (d i).val -
    77 * 21613 * (digitBits (Rounding.Q 4 (x i) (j i))).1.val +
    (half : ℤ) * ((digitBits (Rounding.Q 4 (x i) (j i))).2 + v).val =
    half * (v.val : ℤ) + (f.coeffs k - 77 * err (residue (x i) (j i)) (j i)) + 2 * (half : ℤ) * l
  linarith

def noiseCost (t : Lattice.Tape) (r : Tapes) (h : HeadCoins) (j : Jitter)
    (v : Residues × Residues) (u : FieldVector) : ℝ :=
  witnessCost (magnitude (mainErr t r h v) u j)

open Suite.Encoding.Decoding

theorem unwrap (S : Suite) (t : Lattice.Tape) (a : Digit) (c : Coins) (A : Ring.Matrix)
    (o : R × R) (d : FieldVector) :
    let y := observation S (t,a,c,A,o,d)
    cost y.1 y.2 ≤ noiseCost t c.1 c.2.1 (c.2.2 a) (leftovers A o c.1 c.2.1)
      (tailResidues (product (triples c.1) (Lattice.publicKey A t,d)) (c.2.2 a)) := by
  obtain ⟨w,hw,he⟩ := cancel A o t c.1 c.2.1
  refine dominate _ _ _ fun i => ?_
  exact weight_bound o _ _ d (product (triples c.1) (Lattice.publicKey A t,d)) _
    w _ (by rw [hw];rfl) he _


end QromOT.BatchOT.Grouped.Eight.BCH
