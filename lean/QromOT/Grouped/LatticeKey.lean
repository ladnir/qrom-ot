import QromOT.FixedContext
import QromOT.Grouped.KeyTest
import QromOT.Grouped.LatticeSound
import QromOT.Regev.Gaussian
import QromOT.Regev.Unpack

/-! # From a column of public keys to one standard Gaussian decision-LWE word

The chosen coordinate and the other rows are fixed independently of the
challenge. Only this polynomial-size row context depends on the product
hybrid. The view itself samples the global table and tapes internally.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice
open Cslib Cslib.Crypto QromOT.BatchOTq
open FS.Growing FS.Growing.Regev
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open Shape Shape.Switch
open Cslib.Probability.PMF (pi pi_bind pi_map pi_uniformOfFintype
  uniformOfFintype uniformOfFintype_bind_map uniformOfFintype_map_equiv)
open scoped NNReal
local notation "𝒰" => uniformOfFintype
variable (k : ℕ)

abbrev ColumnRows := Fin (n k) → RowPair k
abbrev Context := Fin (n k) × ColumnRows k
def assemble (r : ColumnRows k) : Challenge (shape k) := (fun i => (r i).1, fun i => (r i).2)

theorem column_real :
    challenge (S := shape k) (key k) true =
      (pi fun _ : Fin (n k) => realRow k).map (assemble k) := by
  unfold realRow
  rw [pi_bind,pi_uniformOfFintype,PMF.map_bind]
  unfold Switch.challenge
  simp only [↓reduceIte]
  refine congrArg (PMF.bind (𝒰 (Fin (n k) → Bits (aSize k)))) (funext fun A => ?_)
  rw [pi_map,pi_uniformOfFintype,PMF.map_comp,QromOT.BatchOTq.Final.samplePi_eval_pi,key_law]
  change (pi fun _ : Fin (n k) => 𝒰 (Bits (kcSize k))).map _ = _
  rw [pi_uniformOfFintype]
  rfl

theorem column_random :
    challenge (S := shape k) (key k) false =
      (pi fun _ : Fin (n k) => 𝒰 (RowPair k)).map (assemble k) := by
  simp only [Switch.challenge,Bool.false_eq_true,↓reduceIte,pi_uniformOfFintype]
  rw [uniformOfFintype_bind_map]
  have h : (𝒰 (Public (shape k) × Column (shape k))).map
      (fun p => (p.1,p.2)) = 𝒰 (Challenge (shape k)) := PMF.map_id _
  rw [h]
  exact (uniformOfFintype_map_equiv (Equiv.arrowProdEquivProdArrow _ _ _)).symm

/-- The simulation inserts exactly the supplied word into one row. -/
def wordTest (f : Test (shape k)) (c : Context k) (x : List Bool) : Game :=
  f (assemble k (Function.update c.2 c.1 (unpack k x)))

def gaussianAdv (g : List Bool → Game) :=
  Game.advantage ((LWE.realEnsemble n samples width gaussianNoise k).bind g)
    ((LWE.uniformEnsemble n samples width k).bind g)

def sampling : ℝ≥0 := samples k * FS.GaussianSampler.error k

theorem one_row (g : RowPair k → Game) :
    Game.advantage ((realRow k).bind g) ((𝒰 (RowPair k)).bind g) ≤
      sampling k + gaussianAdv k (g ∘ unpack k) := by
  have hr : (LWE.realEnsemble n samples width sampledNoise k).bind (g ∘ unpack k) =
      (realRow k).bind g := by
    change ((realLWE k).map Matrix.toBinary).bind _ = _
    rw [← real_law,PMF.bind_map,PMF.bind_map]
    simp only [Function.comp_def,unpack_eq,Equiv.symm_apply_apply]
  have hu : (LWE.uniformEnsemble n samples width k).bind (g ∘ unpack k) =
      (𝒰 (RowPair k)).bind g := by
    unfold LWE.uniformEnsemble
    rw [PMF.bind_map,← uniformOfFintype_map_equiv (matrixPair k),PMF.bind_map]
    simp only [Function.comp_def,unpack_eq,Equiv.symm_apply_apply]
  rw [← hr,← hu]
  refine (Game.advantage_triangle _ _ _).trans (add_le_add ?_ (le_refl _))
  exact Game.advantage_bind_le_of_closeTo
    (LWE.noise_close (n := n) (m := samples) (w := width) (p := sampledNoise)
      (q := gaussianNoise) (gaussianNoise_close k)) _

theorem column_bound (f : Test (shape k)) :
    ∃ c : Context k, advantage (key k) f ≤
      (n k : ℝ) * (↑(sampling k) + ↑(gaussianAdv k (wordTest k f c))) := by
  let : NeZero (n k) := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨c,hc⟩ := QromOT.exists_fixed_context (realRow k) (𝒰 (RowPair k)) (f ∘ assemble k)
  refine ⟨c,?_⟩
  have h := hc.trans (mul_le_mul_of_nonneg_left
    (one_row k (fun x => f (assemble k (Function.update c.2 c.1 x)))) (by positivity))
  unfold advantage
  rw [column_real,column_random,PMF.bind_map,PMF.bind_map]
  have e := NNReal.coe_le_coe.mpr h
  rw [Game.coe_advantage,Game.coe_succProbability,Game.coe_succProbability,
    NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_add] at e
  exact e

end QromOT.BatchOT.Grouped.Lattice
