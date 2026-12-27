import QromOT.Grouped.EightPivot

/-! # From eight-way column tests to one shared-secret rank-two challenge -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Pivot
open Cslib Cslib.Probability.PMF QromOT.BatchOTq
open scoped Classical ENNReal
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option maxRecDepth 2400
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 3000

variable {n : ℕ}

def columns : M32 ≃ Ring.Matrix where
  toFun A := (fun i => A i 0, fun i => A i 1)
  invFun a := Matrix.of fun i j => ![a.1 i, a.2 i] j
  left_inv A := by ext i j; fin_cases j <;> rfl
  right_inv a := rfl

def unzip {X Y : Type} : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def unpack (n : ℕ) : KeyInstances n ≃ Lattice.Instance (Fin n) where
  toFun f := (fun i => columns (f i).1, fun i => (f i).2)
  invFun x i := (columns.symm (x.1 i), x.2 i)
  left_inv _ := by simp
  right_inv _ := by simp

abbrev Source := M32 × (Fin 2 → Lattice.Draw) × (Fin 3 → Lattice.Draw)

def organize : Source ≃ Ring.Matrix × Lattice.Tape where
  toFun x := (columns x.1,(x.2.1 0,x.2.1 1),x.2.2)
  invFun y := (columns.symm y.1, ![y.2.1.1,y.2.1.2],y.2.2)
  left_inv x := by
    refine Prod.ext (columns.symm_apply_apply _) (Prod.ext ?_ rfl)
    funext i
    fin_cases i <;> rfl
  right_inv x := by simp

def makeKey (y : Ring.Matrix × Lattice.Tape) : Key :=
  (columns.symm y.1, Lattice.publicKey y.1 y.2)

theorem single : keyReal = (𝒰 (Ring.Matrix × Lattice.Tape)).map makeKey := by
  rw [← uniformOfFintype_map_equiv organize,PMF.map_comp]
  unfold Source keyReal errors
  rw [← uniformOfFintype_prod,← uniformOfFintype_prod (Fin 2 → Lattice.Draw)]
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine QromOT.BatchOT.KeySwitch.bind_congr' _ fun A =>
    QromOT.BatchOT.KeySwitch.bind_congr' _ fun s =>
    QromOT.BatchOT.KeySwitch.map_congr' _ fun e => ?_
  refine Prod.ext (columns.symm_apply_apply A).symm ?_
  funext i
  simp only [Pi.add_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  rfl

theorem packed (n : ℕ) :
    (realKeys n).map (unpack n) = Lattice.mlwe (Fin n) true := by
  simp only [realKeys,single,pi_map,pi_uniformOfFintype,PMF.map_comp]
  let f (x : (Fin n → Ring.Matrix) × (Fin n → Lattice.Tape)) : Lattice.Instance (Fin n) :=
    (x.1,fun i => Lattice.publicKey (x.1 i) (x.2 i))
  have h : (fun y : Fin n → Ring.Matrix × Lattice.Tape =>
      unpack n (fun i => makeKey (y i))) = f ∘ unzip := by
    funext y
    simp [f,unzip,unpack,makeKey]
  change (𝒰 (Fin n → Ring.Matrix × Lattice.Tape)).map
    (fun y => unpack n (fun i => makeKey (y i))) = _
  rw [h, ← PMF.map_comp, uniformOfFintype_map_equiv, ← uniformOfFintype_prod]
  simp only [PMF.map_bind, PMF.map_comp, Lattice.mlwe, ite_true]
  rfl

theorem packed_uniform (n : ℕ) :
    (uniformKeys n).map (unpack n) = Lattice.mlwe (Fin n) false := by
  rw [uniformKeys,uniformOfFintype_map_equiv]
  exact (uniformOfFintype_prod _ _).symm

/-- If any pivot fails, answer false without running the context. -/
def reduce (t : Lattice.Instance (Fin n) → PMF Bool) (x : Challenge n) : PMF Bool :=
  match switch x with
  | none => PMF.pure false
  | some k => t (unpack n k)

def advantage (t : Challenge n → PMF Bool) :=
  |(((realChallenge n).bind t) true).toReal - (((uniformChallenge n).bind t) true).toReal|

def success (n : ℕ) : ℝ := (pivotProb ^ n).toReal

theorem success_pos (n : ℕ) : 0 < success n :=
  ENNReal.toReal_pos (pow_ne_zero _ pivotProb_ne_zero) (ENNReal.pow_ne_top pivotProb_ne_top)

theorem test_apply (μ : PMF (Challenge n)) (L : PMF (KeyInstances n))
    (hμ : ∀ K, (μ.map switch) (some K) = pivotProb ^ n * L K)
    (t : Lattice.Instance (Fin n) → PMF Bool) :
    ((μ.bind (reduce t)) true).toReal =
      success n * (((L.map (unpack n)).bind t) true).toReal := by
  let h : Option (KeyInstances n) → PMF Bool := fun o => o.elim (PMF.pure false) (t ∘ unpack n)
  have a : μ.bind (reduce t) = (μ.map switch).bind h := by
    rw [PMF.bind_map]
    refine QromOT.BatchOT.KeySwitch.bind_congr' _ fun x => ?_
    simp only [reduce, Function.comp_apply]
    cases switch x <;> rfl
  rw [a,PMF.bind_apply,tsum_fintype,Fintype.sum_option,PMF.bind_map,PMF.bind_apply,tsum_fintype]
  simp only [h,Option.elim_none,Option.elim_some,PMF.pure_apply, ite_eq_right (show true ≠ false by decide),
    mul_zero,zero_add,hμ,mul_assoc,← Finset.mul_sum,ENNReal.toReal_mul,success]

theorem gap_eq (t : Lattice.Instance (Fin n) → PMF Bool) :
    Lattice.gap (G := Fin n) t = advantage (reduce t) / success n := by
  unfold advantage
  rw [test_apply _ _ switch_real, test_apply _ _ switch_uniform, packed, packed_uniform,
    ← mul_sub,abs_mul,abs_of_pos (success_pos n),mul_div_cancel_left₀ _ (success_pos n).ne']
  rfl

end QromOT.BatchOT.Grouped.Eight.Pivot
