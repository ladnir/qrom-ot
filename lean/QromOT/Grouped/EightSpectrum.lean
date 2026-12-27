import QromOT.Grouped.EightResidualLaw
import QromOT.Grouped.EightPacking

/-! # The finite subset expectations used by the numerical decoder calculation -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH
open Cslib Finset Fallback Soft169.Decoder
open QromOT.BatchOT.Grouped.Eight.Ring
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 2600

open Cslib.Probability.PMF
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

abbrev Sample := Lattice.Tape × Tapes × HeadCoins × Jitter ×
  (Residues × Residues) × FieldVector

def sampleLoss (s : Sample) :=
  let (t,r,h,j,v,u) := s
  magnitude (mainErr t r h v) u j

def rivals (a : Pos → ℕ) (j : ℕ) := bad a modulus j ∩ codeSupports

def subsetMean (j : ℕ) (packed : Bool) : ℝ :=
  average (𝒰 Sample) fun s =>
    if packed then ((rivals (sampleLoss s) j).card : ℝ)
    else ((bad (sampleLoss s) modulus j).card : ℝ)

theorem sample_eq :
    noiseMean = average (𝒰 Sample) (fun s => witnessCost (sampleLoss s)) := by
  unfold Sample
  rw [← uniformOfFintype_prod Lattice.Tape,← uniformOfFintype_prod Tapes,
    ← uniformOfFintype_prod HeadCoins,← uniformOfFintype_prod Jitter,
    ← uniformOfFintype_prod (Residues × Residues)]
  simp only [average_bind,average_map]
  rfl

private theorem avg_sum {X : Type} [Fintype X] (d : PMF X)
    (I : Finset ℕ) (f : X → ℕ → ℝ) :
    average d (fun s => ∑ j ∈ I, f s j) = ∑ j ∈ I, average d (fun s => f s j) := by
  simp only [average,mul_sum]
  rw [sum_comm]

private theorem avg_add {X : Type} [Fintype X] (d : PMF X) (f g : X → ℝ) :
    average d (fun s => f s + g s) = average d f + average d g := by
  simp only [average,mul_add,sum_add_distrib]

private theorem avg_div {X : Type} [Fintype X] (d : PMF X) (f : X → ℝ) (a : ℝ) :
    average d (fun s => f s / a) = average d f / a := by
  simp only [average,mul_div_assoc,Finset.sum_div]

def combine (f : ℕ → Bool → ℝ) :=
  (∑ e ∈ Icc 5 10, f (e+5) false / (multiplicity e : ℝ)) +
    (∑ j ∈ Icc 9 18, f j true) + f 19 false

theorem spectrum : noiseMean = combine subsetMean := by
  rw [sample_eq]
  simp only [witnessCost,listCharge,avg_add,avg_sum,avg_div]
  rfl

theorem combine_mono {f g : ℕ → Bool → ℝ}
    (h : ∀ j ∈ Icc 10 15, f j false ≤ g j false)
    (hc : ∀ j ∈ Icc 9 18, f j true ≤ g j true)
    (he : f 19 false ≤ g 19 false) :
    combine f ≤ combine g := by
  refine add_le_add (add_le_add (sum_le_sum fun e h' => ?_) (sum_le_sum hc)) he
  rw [mem_Icc] at h'
  exact div_le_div_of_nonneg_right (h _ (mem_Icc.mpr (by omega))) (by positivity)

/-- Upper endpoints in units of 2⁻⁸⁰ used in check-eight-list.py.
Only the arithmetic combining these endpoints is certified below. -/
def endpoint : ℕ → Bool → ℕ
  | 9, true => 95080000
  | 10, true => 4211000
  | 11, true => 530000
  | 12, true => 38000
  | 13, true => 5100
  | 14, true => 650
  | 15, true => 90
  | 16, true => 24
  | 17, true => 5
  | 18, true => 2
  | 10, false => 432941000000000
  | 11, false => 42852000000000
  | 12, false => 5045000000000
  | 13, false => 647600000000
  | 14, false => 86100000000
  | 15, false => 14551000000
  | 19, false => 96525000
  | _, _ => 0

def estimate (j : ℕ) (packed : Bool) := (endpoint j packed : ℝ) / 2^80

theorem arithmetic :
    216 * combine estimate + (2:ℝ)⁻¹ ^ 201 ≤ (2:ℝ)⁻¹ ^ 43 := by
  have h : Icc 5 10 = ({5,6,7,8,9,10} : Finset ℕ) := by decide
  have k : Icc 9 18 = ({9,10,11,12,13,14,15,16,17,18} : Finset ℕ) := by decide
  have m5 : Fallback.multiplicity 5 = 24040016 := by decide +kernel
  have m6 : Fallback.multiplicity 6 = 1221759 := by decide +kernel
  have m7 : Fallback.multiplicity 7 = 98280 := by decide +kernel
  have m8 : Fallback.multiplicity 8 = 8568 := by decide +kernel
  have m9 : Fallback.multiplicity 9 = 1287 := by decide +kernel
  have m10 : Fallback.multiplicity 10 = 126 := by decide +kernel
  norm_num [combine,estimate,endpoint,h,k,m5,m6,m7,m8,m9,m10]

/-- Combine the certified subset estimates. EightCertTable proves all
seventeen instances and EightFinal applies this lemma to both schedules. -/
theorem numerical_corollary
    (h : ∀ j ∈ Icc 10 15, subsetMean j false ≤ estimate j false)
    (hc : ∀ j ∈ Icc 9 18, subsetMean j true ≤ estimate j true)
    (he : subsetMean 19 false ≤ estimate 19 false)
    {g : ℕ} (hg : g ≤ 108) :
    2 * (g : ℝ) * noiseMean + (2:ℝ)⁻¹ ^ 201 ≤ (2:ℝ)⁻¹ ^ 43 := by
  have hp : 0 ≤ noiseMean := by
    rw [sample_eq]
    simp only [average]
    refine sum_nonneg fun s _ => mul_nonneg ENNReal.toReal_nonneg ?_
    unfold witnessCost listCharge
    positivity
  refine le_trans (add_le_add (mul_le_mul ?_ ?_ hp (by norm_num : (0:ℝ) ≤ 216)) le_rfl) arithmetic
  · exact_mod_cast (by omega : 2*g ≤ 216)
  · rw [spectrum]
    exact combine_mono h hc he

end QromOT.BatchOT.Grouped.Eight.BCH
