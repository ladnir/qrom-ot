module

public import QromOT.Security.FiatShamir.AdaptiveFS
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleHistory.AdaptivePair
import QromOT.Security.OracleSimulation.InitialMixture
import Mathlib.Analysis.Matrix.Hermitian

/-! # Sparse search by a native table-local program

A run may sample, measure, change control flow, and make coherent or classical
oracle queries. The budget is the maximum along a branch. The reference system
is included in the register throughout the argument.
-/

public section
namespace QromOT.BatchOT.NativeFS

open Cslib Cslib.Quantum Cslib.Quantum.TableRegister Cslib.Quantum.PurifiedOracle
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.OracleHistory
open Matrix Finset
open scoped Kronecker BigOperators

variable {I D V Ref : Type} [Fintype I] [DecidableEq I] [Wires V] [Fintype Ref] [DecidableEq Ref]

private theorem histMass_nonneg {α : Type} (Y : ProbOracleComp (ClosedPorts V) α)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) {s : α → ℝ} (hs : ∀ a, 0 ≤ s a) :
    0 ≤ histMass Y u s := by
  rw [histMass_eq_sum]
  exact sum_nonneg fun h _ => mul_nonneg (History.weight_nonneg Y h)
    (mul_nonneg (hs _) (sq_nonneg _))

private theorem weighted_add {E : Type} [NormedAddCommGroup E] (x y : E) (c : ℝ) (hc : 0 ≤ c) :
    2*c*‖x+y‖^2 ≤ (c+2)*(2*‖x‖^2+c*‖y‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*c), sq_nonneg (2*‖x‖-c*‖y‖)]

private theorem hist_add {α : Type} (Y : ProbOracleComp (ClosedPorts V) α)
    (x y : EuclideanSpace ℂ (ClosedDev V Ref)) (s : α → ℝ) (hs : ∀ a, 0 ≤ s a)
    (c : ℝ) (hc : 0 ≤ c) :
    2*c*histMass Y (x+y) s ≤ (c+2)*(2*histMass Y x s + c*histMass Y y s) := by
  classical
  simp only [histMass_eq_sum, map_add, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  let K := (History.kraus Y h ⊗ₖ (1 : Matrix Ref Ref ℂ)).toEuclideanLin
  have t := mul_le_mul_of_nonneg_left (weighted_add (K x) (K y) c hc)
    (mul_nonneg (History.weight_nonneg Y h) (hs (History.output Y h)))
  dsimp only [K] at t
  linarith only [t]

private theorem gate_disturbance {n : ℕ} (w : Fin n ↪ V) (U : (I → D) → Gate n)
    (A : Option I → Matrix (ClosedDev V Ref) (ClosedDev V Ref) ℂ)
    (loc : IsLocalKraus (V := fun _ : I => D) (fun (_ : Unit) H => placedGate Ref w (U H)) A)
    (H v : I → D) (ψ : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ i, ‖(placedGate Ref w (U (Function.update H i (v i)))).toEuclideanLin ψ -
      (placedGate Ref w (U H)).toEuclideanLin ψ‖^2 ≤ 4*‖ψ‖^2 := by
  classical
  let M (h : I → D) := placedGate Ref w (U h)
  have normGate (h : I → D) (u : EuclideanSpace ℂ (ClosedDev V Ref)) :
      ‖(M h).toEuclideanLin u‖ = ‖u‖ :=
    norm_placedGate w (U h) u
  have row (i : I) : let G := Function.update H i (v i)
      ‖(M G).toEuclideanLin ψ - (M H).toEuclideanLin ψ‖^2 ≤ 4*‖(A (some i)).toEuclideanLin ψ‖^2 := by
    let G := Function.update H i (v i)
    have id : M G - M H = (M G - M H) * A (some i) := calc
      _ = (M G - M H) * ∑ j, A j := by rw [loc.sum_eq_one, Matrix.mul_one]
      _ = _ := by
        rw [Matrix.mul_sum]
        apply Fintype.sum_eq_single (some i)
        intro j hj
        rw [sub_mul, sub_eq_zero]
        cases j with
        | none => exact loc.local_none () G H
        | some j => exact loc.local_some () j G H (Function.update_of_ne (by simpa using hj) ..)
    have eq := congrArg (fun m : Matrix (ClosedDev V Ref) _ ℂ => m.toEuclideanLin ψ) id
    simp only [toEuclideanLin_mul_apply, map_sub, LinearMap.sub_apply] at eq
    dsimp only
    rw [eq]
    have h := norm_sub_le ((M G).toEuclideanLin ((A (some i)).toEuclideanLin ψ))
      ((M H).toEuclideanLin ((A (some i)).toEuclideanLin ψ))
    rw [normGate, normGate] at h
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  have all : ∑ j, ‖(A j).toEuclideanLin ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have proj (j) : ‖(A j).toEuclideanLin ψ‖ ^ 2 =
        RCLike.re (inner ℂ ψ ((A j).toEuclideanLin ψ)) := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ),
        (isSymmetric_toEuclideanLin_iff.2 (loc.isHermitian j)) ψ, ← toEuclideanLin_mul_apply,
        loc.mul_self]
    rw [sum_congr rfl fun j _ => proj j, ← map_sum, ← inner_sum, ← LinearMap.sum_apply,
      ← map_sum, loc.sum_eq_one, Matrix.toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq]
  rw [Fintype.sum_option] at all
  refine (sum_le_sum fun i _ => row i).trans ?_
  rw [← mul_sum]
  linarith [sq_nonneg ‖(A none).toEuclideanLin ψ‖]


/-- Summing over possible output addresses, each tested under its own changed table,
costs at most (2Q+1)². Classical reads and coherent calls each cost one. -/
theorem diagonal {q : ℕ} {Y : (I → D) → ProbOracleComp (ClosedPorts V) (Option I)}
    (locality : TableLocal (Val := fun _ : I => D) Ref q Y) (H v : I → D)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) :
    ∑ i, histMass (Y (Function.update H i (v i))) u (fun a => if a = some i then 1 else 0) ≤
      (2*(q:ℝ)+1)^2 * ‖u‖^2 := by
  classical
  let G i := Function.update H i (v i)
  let hit (i : I) (a : Option I) : ℝ := if a = some i then 1 else 0
  have cap (i) (P : ProbOracleComp (ClosedPorts V) (Option I)) (z : EuclideanSpace ℂ (ClosedDev V Ref)) :
      histMass P z (hit i) ≤ ‖z‖^2 := by
    rw [histMass_eq_sum]
    refine le_trans ?_ (History.sum_weight_mul_norm_sq P z).le
    refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (History.weight_nonneg P h)
    exact mul_le_of_le_one_left (sq_nonneg _) (by unfold hit; split <;> norm_num)
  change ∑ i, histMass (Y (G i)) u (hit i) ≤ _
  induction locality generalizing u with
  | @pure q a =>
    change (∑ i, histMass (PFunctor.FreeM.pure a) u (hit i)) ≤ _
    simp_rw [histMass_pure]
    cases a <;> simp [hit, ite_mul] <;>
      nlinarith [sq_nonneg (q:ℝ), sq_nonneg ‖u‖, mul_nonneg (Nat.cast_nonneg q) (sq_nonneg ‖u‖),
        mul_nonneg (sq_nonneg (q:ℝ)) (sq_nonneg ‖u‖)]
  | mono h _ ih => exact (ih u).trans (by gcongr)
  | @sample q k cont _ ih =>
    simp_rw [histMass_sample]
    rw [sum_comm]
    simp only [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun j _ => ih j u))
      (by positivity : 0 ≤ ((k:ℝ)+1)⁻¹)).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  | measure w cont _ ih =>
    simp_rw [histMass_measure]
    rw [sum_comm]
    exact (sum_le_sum fun j _ => ih j _).trans_eq (by rw [← mul_sum, sum_norm_sq_placedOutcome])
  | same w U cont _ ih =>
    simpa only [histMass_unitary, norm_placedGate] using ih ((placedGate Ref w U).toEuclideanLin u)
  | @read q x cont _ ih =>
    have row (i) : histMass (cont (G i x) (G i)) u (hit i) ≤
        histMass (cont (H x) (G i)) u (hit i) + (if i = x then ‖u‖^2 else 0) := by
      by_cases hi : i = x
      · rw [ite_eq_left hi]; exact (cap ..).trans (le_add_of_nonneg_left (histMass_nonneg _ _ (by
          intro a; simp [hit]; split_ifs <;> norm_num)))
      · simp [G, Function.update_of_ne (Ne.symm hi), hi]
    refine (sum_le_sum fun i _ => row i).trans ?_
    rw [sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    have j := ih (H x) u
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg q) (sq_nonneg ‖u‖), sq_nonneg ‖u‖]
  | @query q k w U A loc cont _ ih =>
    let c : ℝ := 2*q+1
    have hc : 0 < c := by dsimp [c]; positivity
    let M (h : I → D) := (placedGate Ref w (U h)).toEuclideanLin
    let x := M H u
    let z i := M (G i) u - x
    let P i := cont (G i) ()
    have row (i) : 2*c*histMass (P i) (M (G i) u) (hit i) ≤
        (c+2)*(2*histMass (P i) x (hit i) + c*‖z i‖^2) := by
      have j := hist_add (P i) x (z i) (hit i) (fun a => by dsimp [hit]; split_ifs <;> norm_num) c hc.le
      rw [show x + z i = M (G i) u by dsimp [z]; abel] at j
      exact j.trans (by gcongr; exact cap ..)
    have total := sum_le_sum (s := univ) fun i _ => row i
    simp only [← mul_sum, sum_add_distrib] at total
    have good : (∑ i, histMass (P i) x (hit i)) ≤ c^2 * ‖u‖^2 := by
      simpa only [x, M, norm_placedGate] using ih x
    have noise : ∑ i, ‖z i‖^2 ≤ 4*‖u‖^2 := gate_disturbance w U A loc H v u
    have total' := total.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left good (by norm_num)) (mul_le_mul_of_nonneg_left noise hc.le))
      (by linarith : 0 ≤ c+2))
    simp only [histMass_unitary]
    apply le_of_mul_le_mul_left (a := 2*c) _ (by positivity)
    convert total' using 1; dsimp [c]; push_cast; ring


/-- An optional address selected by a native table-local program. A run returning
none scores zero. The expectation is unconditional on emitting a packet. -/
theorem sparseSearch [Fintype D] [Nonempty D] {q : ℕ}
    {Y : (I → D) → ProbOracleComp (ClosedPorts V) (Option I)}
    (locality : TableLocal (Val := fun _ : I => D) Ref q Y)
    (u : EuclideanSpace ℂ (ClosedDev V Ref)) (unit : ‖u‖ = 1)
    (mark : I → D → Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (density : ∀ i, (𝔼 v : D, if mark i v then (1 : ℝ) else 0) ≤ δ) :
    (𝔼 H : I → D, histMass (Y H) u (fun a => (a.map (fun i => if mark i (H i) then (1:ℝ) else 0)).getD 0)) ≤
      δ*(2*(q:ℝ)+1)^2 := by
  classical
  let w (H : I → D) (i : I) := histMass (Y H) u (fun a => if a = some i then 1 else 0)
  have decompose (H : I → D) :
      histMass (Y H) u (fun a => (a.map (fun i => if mark i (H i) then (1:ℝ) else 0)).getD 0) =
        ∑ i, if mark i (H i) then w H i else 0 := by
    have distribute (p : Prop) [Decidable p] (f : History (Y H) → ℝ) :
        (if p then ∑ h, f h else 0) = ∑ h, if p then f h else 0 := by
      by_cases hp : p <;> simp [hp]
    simp only [w, histMass_eq_sum, distribute]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    cases History.output (Y H) j with
    | none => simp
    | some i =>
      rw [Fintype.sum_eq_single i (fun x hx => by simp [Ne.symm hx])]
      cases hm : mark i (H i) <;> simp [hm]
  simp_rw [decompose]
  apply AdaptiveFS.adaptive_mean id w (fun H i => histMass_nonneg _ _ (by intro a; split_ifs <;> norm_num))
    mark _ _ density hδ
  intro H v
  simpa only [id_eq, w, unit, one_pow, mul_one] using diagonal locality H v u


/-- Marked output probability in the native mixed-state execution, including an
arbitrary reference system. A missing packet contributes zero. -/
theorem sparseSearchDevice [Fintype D] [Nonempty D] {q : ℕ}
    {Y : (I → D) → ProbOracleComp (ClosedPorts V) (Option I)}
    (locality : TableLocal (Val := fun _ : I => D) Ref q Y)
    (s : DeviceState (Wires.card V) Ref Unit)
    (mark : I → D → Bool) {δ : ℝ} (hδ : 0 ≤ δ)
    (density : ∀ i, (𝔼 v : D, if mark i v then (1 : ℝ) else 0) ≤ δ) :
    (𝔼 H : I → D, ∑ b : Option I,
      (b.map (fun i => if mark i (H i) then (1:ℝ) else 0)).getD 0 *
      ((ProbOracleComp.runWith (closedHandler V) (Y H) s).map Prod.fst b).toReal) ≤
      δ*(2*(q:ℝ)+1)^2 := by
  classical
  let G (H : I → D) (b : Option I) : ℝ :=
    (b.map (fun i => if mark i (H i) then (1:ℝ) else 0)).getD 0
  change (𝔼 H : I → D, ∑ b, G H b * _) ≤ _
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  refine closed_average_le_of_pure Y (fun b H => G H b) s fun ψ hψ => ?_
  simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, histMass_eq_sum_runWith _ _ hψ, G]
    using sparseSearch locality ψ hψ mark hδ density

end QromOT.BatchOT.NativeFS
