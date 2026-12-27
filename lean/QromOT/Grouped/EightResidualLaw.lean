import QromOT.Grouped.EightUnwrap

/-! # The independent finite draws in the decoder error bound -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH
open Cslib Finset Fallback Soft169.Decoder
open QromOT.BatchOT.Grouped.Eight.Ring
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 2600

open Suite.Encoding.Decoding Cslib.Probability.PMF
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

theorem inject {M : ℕ} (j : Fin M) (hm : (M : ZMod q) ≠ 0) :
    Function.Injective (fun x => residue x j) := by
  intro x y h
  exact mul_left_cancel₀ hm (add_right_cancel (sub_left_inj.mp (add_right_cancel h)))

def headPerm (x : R) (h : Noise) : R ≃ Residues :=
  Equiv.ofBijective (fun o => leftOver x o h) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,Fintype.card_congr Negacyclic.coeffsEquiv⟩
    intro a b eq
    apply add_left_cancel (a := x)
    exact Negacyclic.coeffs_injective (funext fun i =>
      inject (h i) (by decide) (congrFun eq i)))

def tailPerm (x : FieldVector) (j : Jitter) : Equiv.Perm FieldVector :=
  Equiv.ofBijective (fun d => tailResidues (x+d) j) (Finite.injective_iff_bijective.mp (by
    intro a b eq
    apply add_left_cancel (a := x)
    exact funext fun i => inject (j i) (by decide) (congrFun eq i)))

theorem reindex {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (e : X ≃ Y) (f : Y → ℝ) :
    average (𝒰 X) (fun x => f (e x)) = average (𝒰 Y) f := by
  rw [← average_map _ e f, uniformOfFintype_map_equiv]

def atCoins (t : Lattice.Tape) (r : Tapes) (h : HeadCoins) (j : Jitter) :=
  average (𝒰 (Residues × Residues)) fun v => average (𝒰 FieldVector) (noiseCost t r h j v)

theorem offset_bound (S : Suite) (t : Lattice.Tape) (a : Digit) (c : Coins) (A : Ring.Matrix) :
    (average (𝒰 (R × R)) fun o => average (𝒰 FieldVector) fun d =>
      let y := observation S (t,a,c,A,o,d)
      cost y.1 y.2) ≤ atCoins t c.1 c.2.1 (c.2.2 a) := by
  let e := (headPerm (Ring.inner A.1 (triples c.1)) c.2.1.1).prodCongr
    (headPerm (Ring.inner A.2 (triples c.1)) c.2.1.2)
  let f := tailPerm (low (Ring.inner (Lattice.publicKey A t) (triples c.1))) (c.2.2 a)
  unfold atCoins
  rw [← reindex e]
  refine average_mono _ fun o => ?_
  conv_rhs => rw [← reindex f]
  refine average_mono _ fun d => ?_
  have ho : e o = leftovers A o c.1 c.2.1 := rfl
  have hd : f d = tailResidues (product (triples c.1) (Lattice.publicKey A t,d)) (c.2.2 a) := rfl
  rw [ho,hd]
  exact unwrap S t a c A o d

def noiseMean : ℝ :=
  average (𝒰 Lattice.Tape) fun t => average (𝒰 Tapes) fun r =>
    average (𝒰 HeadCoins) fun h => average (𝒰 Jitter) (atCoins t r h)

theorem selected (a : Digit) (f : Jitter → ℝ) :
    average (𝒰 Rands) (fun b => f (b a)) = average (𝒰 Jitter) f := by
  rw [← average_map _ (fun b : Rands => b a) f, ← pi_uniformOfFintype,pi_map_eval]

theorem noise_bound (S : Suite) : chargeMean S ≤ noiseMean := by
  unfold chargeMean noiseMean
  simp only [Suite.Encoding.Decoding.law,Lattice.key,ProbComp.eval_uniform,average_bind,
    average_map,coins_uniform]
  refine average_mono _ fun t => ?_
  conv_rhs => rw [← average_const (𝒰 Digit) (average _ _)]
  refine average_mono _ fun a => ?_
  unfold Coins
  rw [← uniformOfFintype_prod Tapes, ← uniformOfFintype_prod HeadCoins]
  simp only [average_map,average_bind]
  refine average_mono _ fun r => average_mono _ fun h => ?_
  rw [← selected a]
  refine average_mono _ fun b => ?_
  conv_rhs => rw [← average_const (𝒰 Ring.Matrix) (atCoins _ _ _ _)]
  exact average_mono _ fun A => offset_bound S t a (r,h,b) A


end QromOT.BatchOT.Grouped.Eight.BCH
