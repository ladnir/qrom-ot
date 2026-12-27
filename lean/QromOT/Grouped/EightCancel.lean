import QromOT.Grouped.EightNoise

/-! # Cancellation of the public matrix in the integer decoder errors -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH
open Cslib Finset Fallback Soft169.Decoder
open QromOT.BatchOT.Grouped.Eight.Ring
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 2600

def mainErr (t : Lattice.Tape) (r : Tapes) (j : HeadCoins)
    (v : Residues × Residues) : ZRing :=
  centered (Lattice.secret t).1 * headErr v.1 j.1 +
  centered (Lattice.secret t).2 * headErr v.2 j.2 -
  (308:ℤ) • (∑ k, centered (Lattice.error t k) * signedTape r k)

theorem reduce_dot (t : Lattice.Tape) (r : Tapes) :
    reduce (∑ k, centered (Lattice.error t k) * signedTape r k) =
      Ring.inner (Lattice.error t) (triples r) := by
  simp only [Ring.inner,Fin.sum_univ_three,reduce_add,reduce_mul,reduce_centered,reduce_tape]

def leftovers (A : Ring.Matrix) (o : R × R) (r : Tapes) (j : HeadCoins) :=
  (leftOver (Ring.inner A.1 (triples r)) o.1 j.1, leftOver (Ring.inner A.2 (triples r)) o.2 j.2)

theorem cancel (A : Ring.Matrix) (o : R × R) (t : Lattice.Tape)
    (r : Tapes) (j : HeadCoins) :
    ∃ w : ZRing, reduce w = Ring.inner (Lattice.publicKey A t) (triples r) ∧
      predictor o (Lattice.secret t) (head A o (triples r) j) =
        (308:ℤ) • w + mainErr t r j (leftovers A o r j) := by
  obtain ⟨x,hx,ex⟩ := lifted (Ring.inner A.1 (triples r)) o.1 j.1
  obtain ⟨y,hy,ey⟩ := lifted (Ring.inner A.2 (triples r)) o.2 j.2
  refine ⟨centered (Lattice.secret t).1 * x + centered (Lattice.secret t).2 * y +
    ∑ k, centered (Lattice.error t k) * signedTape r k, ?_,?_⟩
  · rw [reduce_add,reduce_dot,reduce_add,reduce_mul,reduce_mul,hx,hy,reduce_centered,reduce_centered]
    simp only [Lattice.publicKey,Ring.inner,Fin.sum_univ_three]
    ring
  · simp only [predictor,head,Equiv.symm_apply_apply,columnHead]
    change centered (Lattice.secret t).1 *
      undo (Rounding.Qvec 154 (Ring.inner A.1 (triples r) + o.1).coeffs j.1) o.1 +
      centered (Lattice.secret t).2 *
      undo (Rounding.Qvec 154 (Ring.inner A.2 (triples r) + o.2).coeffs j.2) o.2 = _
    rw [ex,ey]
    simp only [mainErr,leftovers,mul_add,mul_smul_comm,smul_add]
    abel

def carry (b : Bins) := (splitTail parity (pack b)).1
def msg (b : Bins) := (splitTail parity (pack b)).2

theorem carry_bit (b : Bins) (i : Pos) :
    rest (carry b) i = (digitBits (b i)).2 + encode (msg b) (position i) := by
  obtain ⟨k,rfl⟩ := (finSumFinEquiv : Fin 272 ⊕ Fin 36 ≃ Fin 308).surjective i
  cases k with
  | inl a =>
    rw [rest, Equiv.symm_apply_apply, Sum.elim_inl]
    have e : position ((finSumFinEquiv : Fin 272 ⊕ Fin 36 ≃ Fin 308) (Sum.inl a)) = ⟨36+a.val,by omega⟩ := by
      simp only [position,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl
    rw [e,systematic]
    exact (add_self_eq_zero_of_zmod2 ((digitBits (b ((finSumFinEquiv : Fin 272 ⊕ Fin 36 ≃ Fin 308) (Sum.inl a)))).2)).symm
  | inr a =>
    rw [rest, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [position,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl

theorem bit_arith (b : ZMod 4) (x : ZMod 2) :
    ∃ z : ℤ, (b.val : ℤ) + 2 * ((digitBits b).2 + x).val - (digitBits b).1.val =
      2 * x.val + 4 * z := by
  have p : ∀ a : ZMod 4, ∀ e : ZMod 2,
      ((a.val : ℤ) + 2 * ((digitBits a).2 + e).val - (digitBits a).1.val - 2 * e.val) % 4 = 0 :=
    by decide +kernel
  obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero (p b x)
  exact ⟨z, by omega⟩

theorem tail_arith (x d : ZMod q) (j : Fin 4) (w : ℤ) (v : ZMod 2)
    (hw : x = (w : ZMod q) + d) :
    let b := Rounding.Q 4 x j
    ∃ z : ℤ, 308 * w + 308 * d.val - 77 * 21613 * (digitBits b).1.val +
      (half : ℤ) * ((digitBits b).2 + v).val =
      half * (v.val : ℤ) - 77 * err (residue x j) j + (2 * (half : ℤ)) * z := by
  have h : ((x.val : ℤ) : ZMod q) = ((w + d.val : ℤ) : ZMod q) := by
    rw [Int.cast_natCast,Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,hw]
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp h
  obtain ⟨l,hl⟩ := rounded x j
  obtain ⟨m,hm⟩ := bit_arith (Rounding.Q 4 x j) v
  norm_num only [q, Nat.cast_ofNat] at hk hl
  dsimp only
  refine ⟨k + m - l, ?_⟩
  norm_num only [half,Nat.cast_ofNat,Nat.cast_mul]
  linarith

theorem circle_bound (z : ℕ) (v : ZMod 2) (x k : ℤ)
    (hz : z < 2 * half) (h : (z : ℤ) = half * (v.val : ℤ) + x + 2 * (half : ℤ) * k) :
    circleDist half z (decide (v ≠ 0)) ≤ x.natAbs := by
  have hv : v = 0 ∨ v = 1 := by exact (show ∀ u : ZMod 2, u = 0 ∨ u = 1 by decide) v
  rcases hv with rfl | rfl
  · rw [ZMod.val_zero] at h
    norm_num [circleDist,half] at *
    omega
  · rw [show (1 : ZMod 2).val = 1 by decide] at h
    norm_num [circleDist,half] at *
    omega

end QromOT.BatchOT.Grouped.Eight.BCH
