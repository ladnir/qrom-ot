import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionMasked

/-! A correctly masked packed class check, in the configured finite coordinate orders. -/
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib EchoOT.BatchOT CorruptSender GaussF2

variable {P : Params}

private theorem classEval (a : P.Row → ZMod 2) (x : Fin (Fintype.card P.Row) → Bool) :
    GaussF2.eval (fun i => ofZ (a (P.rowEnum.symm i))) x = false ↔
      dot a (fun i => toZ (x (P.rowEnum i))) = 0 := by
  rw [← toZ_eq_zero,toZ_eval]
  unfold dot
  simp only [toZ_ofZ]
  have he : (∑ i, a (P.rowEnum.symm i) * toZ (x i)) =
      ∑ i, a i * toZ (x (P.rowEnum i)) := by
    exact Fintype.sum_equiv P.rowEnum.symm _ _ (fun i => by rw [Equiv.apply_symm_apply])
  rw [he]

theorem packedClassCheck_exact (C : P.Check ≃ Fin (Fintype.card P.Check)) (solve : ClassSolver P)
    (hs : solve.Correct) (a : P.Check → P.Row → ZMod 2) (mask : P.Row → Bool) (eqs : P.Check → Bool) :
    maskedKernel (Fintype.card P.Row)
      ((List.finRange (Fintype.card P.Check)).map fun j =>
        (List.ofFn (fun i => ofZ (a (C.symm j) (P.rowEnum.symm i))),eqs (C.symm j)))
      (List.ofFn (fun i => mask (P.rowEnum.symm i))) = (solve a mask eqs).isSome := by
  rw [maskedKernel_exact]
  let m := fun i => mask (P.rowEnum.symm i)
  let e := fun j => eqs (C.symm j)
  let c := fun j i => ofZ (a (C.symm j) (P.rowEnum.symm i))
  let sys := ((List.finRange (Fintype.card P.Check)).filter e).map c
  change (findNonzeroOn m sys).isSome = (solve a mask eqs).isSome
  apply Bool.eq_iff_iff.mpr
  rw [solver_success_iff solve hs]
  have hsys (x : Fin (Fintype.card P.Row) → Bool) :
      Sat sys x ↔ ∀ j, eqs j = true → dot (a j) (fun i => toZ (x (P.rowEnum i))) = 0 := by
    constructor
    · intro h j hj
      apply (classEval (a j) x).mp
      have he : e (C j) = true := by simpa [e] using hj
      have hm : c (C j) ∈ sys := List.mem_map.mpr ⟨C j,by simp [he],rfl⟩
      simpa [c] using h _ hm
    · intro h r hr
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
      have he : eqs (C.symm j) = true := (List.mem_filter.mp hj).2
      exact (classEval _ x).mpr (h _ he)
  cases hf : findNonzeroOn m sys with
  | some x =>
    simp only [Option.isSome_some,true_iff]
    obtain ⟨hSat,hNz,hMask⟩ := findNonzeroOn_sound hf
    let w := fun i => toZ (x (P.rowEnum i))
    refine ⟨w,?_,fun i hm => ?_,(hsys x).mp hSat⟩
    · intro hw
      apply hNz
      funext i
      apply (toZ_eq_zero (x i)).mp
      simpa [w] using congrFun hw (P.rowEnum.symm i)
    · have hmi : m (P.rowEnum i) = false := by simpa [m] using hm
      change toZ (x (P.rowEnum i)) = 0
      rw [hMask (P.rowEnum i) hmi]
      rfl
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff,not_exists]
    rintro w ⟨hNz,hMask,hSat⟩
    let x := fun i => ofZ (w (P.rowEnum.symm i))
    have hx : (fun i => toZ (x (P.rowEnum i))) = w := by
      funext i
      simp [x,toZ_ofZ]
    have z := findNonzeroOn_complete hf x ((hsys x).mpr (by rw [hx]; exact hSat))
      (fun i hi => by rw [show x i = ofZ (w (P.rowEnum.symm i)) from rfl,hMask _ hi]; rfl)
    apply hNz
    rw [← hx,z]
    rfl

end EchoOT.BatchOT.Global.M6SimQPTExplicit
