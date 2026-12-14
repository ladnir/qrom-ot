module

public import EchoOT.BatchOT.Sender.Sim
public import EchoOT.BatchOT.GaussF2
public import EchoOT.BatchOT.Instance

/-!
# The class solver and the simulator configuration at `batch169`

*Vendored excerpt* of `lean/EchoOT/BatchOT/Sender/Batch169.lean`, lines 54–168 (see
`output/final/vendored-f2.md`): the class solver `gaussSolver` (`GaussF2.findNonzeroOn` read back
in `ZMod 2`) with its contract `gaussSolver_correct`, the configuration `cfg169` with its field
lemmas, `cfg169_complete`, `cfg169_solve_correct`, and `nonempty_outSeed`. The imports
`Sender.Main` (old model) and `GaussF2` are replaced by the vendored `Sender.Sim` (`ClassSolver`,
`SimConfig`), `GaussF2` and `Instance`; `open Extraction` is dropped (nothing of it is used here).
The security statements, the oracle terms and the operation budget (old model) are not vendored.
The source's module docstring is replaced by this one; the excerpt is otherwise unchanged.
-/

@[expose] public section

namespace EchoOT.BatchOT.CorruptSender.Batch169

open Instance
open scoped BigOperators

/-! ### The class solver -/

/-- The active equations `⟨a j, x⟩ = 0` (`eqs j = true`) as a `GaussF2.System`. -/
def activeSystem {m n : ℕ} (a : Fin m → Fin n → ZMod 2) (eqs : Fin m → Bool) :
    GaussF2.System n :=
  ((List.finRange m).filter eqs).map fun j i => GaussF2.ofZ (a j i)

/-- Gaussian elimination on the active equations with the support mask (`findNonzeroOn`),
read back in `ZMod 2`. -/
def finSolver {m n : ℕ} (a : Fin m → Fin n → ZMod 2) (mask : Fin n → Bool)
    (eqs : Fin m → Bool) : Option (Fin n → ZMod 2) :=
  (GaussF2.findNonzeroOn mask (activeSystem a eqs)).map fun x i => GaussF2.toZ (x i)

theorem sat_activeSystem_iff {m n : ℕ} (a : Fin m → Fin n → ZMod 2) (eqs : Fin m → Bool)
    (x : Fin n → Bool) :
    GaussF2.Sat (activeSystem a eqs) x ↔
      ∀ j, eqs j = true → dot (a j) (fun i => GaussF2.toZ (x i)) = 0 := by
  simp only [GaussF2.Sat, activeSystem, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, dot,
    ← GaussF2.toZ_eq_zero, GaussF2.toZ_eval, GaussF2.toZ_ofZ]

theorem toZ_eq_zero_fun {n : ℕ} {x : Fin n → Bool}
    (h : (fun i => GaussF2.toZ (x i)) = 0) : x = fun _ => false :=
  funext fun i => (GaussF2.toZ_eq_zero _).1 (congrFun h i)

/-- Soundness of `finSolver`. -/
theorem finSolver_sound {m n : ℕ} {a : Fin m → Fin n → ZMod 2} {mask : Fin n → Bool}
    {eqs : Fin m → Bool} {w : Fin n → ZMod 2} (h : finSolver a mask eqs = some w) :
    w ≠ 0 ∧ (∀ i, mask i = false → w i = 0) ∧ ∀ j, eqs j = true → dot (a j) w = 0 := by
  simp only [finSolver, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨hs, hne, hsupp⟩ := GaussF2.findNonzeroOn_sound hx
  refine ⟨fun h0 => hne (toZ_eq_zero_fun h0), fun i hi => ?_, (sat_activeSystem_iff a eqs x).1 hs⟩
  show GaussF2.toZ (x i) = 0
  rw [hsupp i hi]
  rfl

theorem ofZ_eq_false_of_eq_zero {z : ZMod 2} (h : z = 0) : GaussF2.ofZ z = false := by
  subst h; rfl

/-- Completeness of `finSolver`. -/
theorem finSolver_complete {m n : ℕ} {a : Fin m → Fin n → ZMod 2} {mask : Fin n → Bool}
    {eqs : Fin m → Bool} (h : finSolver a mask eqs = none) (w : Fin n → ZMod 2)
    (hsupp : ∀ i, mask i = false → w i = 0) (heqs : ∀ j, eqs j = true → dot (a j) w = 0) :
    w = 0 := by
  simp only [finSolver, Option.map_eq_none_iff] at h
  have hw : (fun i => GaussF2.toZ (GaussF2.ofZ (w i))) = w := funext fun i => GaussF2.toZ_ofZ _
  have hs : GaussF2.Sat (activeSystem a eqs) fun i => GaussF2.ofZ (w i) :=
    (sat_activeSystem_iff a eqs _).2 (by rw [hw]; exact heqs)
  have h0 := GaussF2.findNonzeroOn_complete h _ hs
    fun i hi => ofZ_eq_false_of_eq_zero (hsupp i hi)
  funext i
  have hi : GaussF2.ofZ (w i) = false := congrFun h0 i
  rw [← GaussF2.toZ_ofZ (w i), hi]
  rfl

/-- A 3 × 4 system whose nonzero solution is `1111` (`GaussF2.exampleSys`). -/
example : (finSolver ![![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1]] (fun _ => true)
    (fun _ => true)).map List.ofFn = some [1, 1, 1, 1] := by decide

/-- With coordinate `3` masked out, only the zero solution is left. -/
example : finSolver ![![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1]] ![true, true, true, false]
    (fun _ => true) = none := by decide

/-- The class solver of the simulator at `batch169`: Gaussian elimination over `𝔽₂`
(`GaussF2.findNonzeroOn`) on the 169 unknowns, with the active checks as equations and one unit
equation per masked-out row. -/
def gaussSolver : ClassSolver batch169 := finSolver (m := 1989) (n := 169)

/-- `gaussSolver` meets the contract `ClassSolver.Correct`. -/
theorem gaussSolver_correct : gaussSolver.Correct := fun _ _ _ =>
  ⟨fun _ h => finSolver_sound h, fun h => finSolver_complete h⟩

/-! ### The simulator configuration -/

/-- The simulator's configuration at `batch169`: all 169 rows and all 1989 checks in index
order, the Gaussian solver, and `6` ring multiplications per key generation (`A *ᵥ s` with
`A ∈ 𝓡^{3×2}`, `s ∈ 𝓡²`; the addition of `e` is not a multiplication). -/
def cfg169 : SimConfig batch169 where
  rows := List.finRange 169
  checks := List.finRange 1989
  solve := gaussSolver
  keyMuls := 6

/-! The fields of `cfg169` are read through these lemmas. A bare defeq check such as
`cfg169.checks =?= List.finRange 1989` makes the unifier unfold the right-hand side first (the
projection on the left is stuck until `cfg169` is unfolded) and run into the recursion depth
limit, so the lemmas unfold `cfg169` by `simp` first. -/

theorem cfg169_rows : cfg169.rows = List.finRange 169 := by simp only [cfg169]; rfl

theorem cfg169_checks : cfg169.checks = List.finRange 1989 := by simp only [cfg169]; rfl

theorem cfg169_solve : cfg169.solve = gaussSolver := by simp only [cfg169]

theorem cfg169_keyMuls : cfg169.keyMuls = 6 := by simp only [cfg169]

theorem cfg169_complete : cfg169.Complete := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [cfg169_rows]; exact List.mem_finRange (n := 169) i
  · rw [cfg169_checks]; exact List.mem_finRange (n := 1989) j

theorem cfg169_solve_correct : cfg169.solve.Correct := by
  rw [cfg169_solve]; exact gaussSolver_correct

/-- The output-map seed type `GF(2⁶⁴)²` is nonempty. -/
theorem nonempty_outSeed : Nonempty batch169.OutSeed :=
  ⟨((0 : Field64.F64), (0 : Field64.F64))⟩

end EchoOT.BatchOT.CorruptSender.Batch169
