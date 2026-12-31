import Batteries.Tactic.OpenPrivate
import QromOT.Efficiency.Simulator.Sender.DecisionSolver
import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense

/-! Homogeneous kernel nonemptiness by a single pass of the checked dense elimination. -/
set_option maxHeartbeats 2500000
namespace QromOT.BatchOT.Global.SimQPTExplicit
open Cslib Cslib.Complexity.XORSAT.Dense
open Turing.MultiTapeTM ComputableInPolyTime
local notation "eliminateColumn" => Cslib.Complexity.XORSAT.Dense.step
open private dot_cons step_polyTime from CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense

def pivotMissing (F : System) : Bool :=
  !(F.any (fun e => e.coeffs.headD false))

def kernelStep (s : Bool × System) : Bool × System :=
  if s.1 || pivotMissing s.2 then (true,[]) else (false,eliminateColumn s.2)

def kernelNonzero (q : Input) : Bool := ((kernelStep^[q.width]) (false,q.rows)).1

theorem kernelStep_ppt :
    ComputableInPolyTime kernelStep (encProd encBool encSystem) (encProd encBool encSystem) := by
  have hm : ComputableInPolyTime pivotMissing encSystem encBool := by
    unfold pivotMissing
    fun_prop
  unfold kernelStep
  exact ((fst encBool encSystem).bool_or' (hm.comp (snd encBool encSystem))).ite
    (const (true,[])) ((const false).prod (step_polyTime.comp (snd encBool encSystem)))

theorem kernelNonzero_ppt : ComputableInPolyTime kernelNonzero encInput encBool := by
  have hloop : ComputableInPolyTime
      (fun q : Input => (kernelStep^[q.width]) (false,q.rows)) encInput (encProd encBool encSystem) :=
    .iterate_of_bounded_growth (by fun_prop) (by fun_prop) kernelStep_ppt (growth := 0) (by
      intro ⟨b,s⟩
      unfold kernelStep
      split
      · have hn : (encSystem ([] : System)).length ≤ (encSystem s).length := by
          cases s <;> simp [encSystem,encList_cons]
        simp only [encProd_apply,List.length_append,length_delimit]
        have hb (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl
        simp only [hb]
        omega
      · have h := length_step_le s
        simp only [encProd_apply,List.length_append,length_delimit]
        have hb (b : Bool) : (encBool b).length = 1 := by cases b <;> rfl
        simp only [hb]
        omega)
  exact (fst encBool encSystem).comp hloop

theorem pivotMissing_iff (F : System) :
    pivotMissing F = true ↔ ∀ e ∈ F, e.coeffs.headD false = false := by
  simp [pivotMissing,List.any_eq_false]

theorem homogeneous_step {F : System} (h : ∀ e ∈ F, e.rhs = false) :
    ∀ e ∈ eliminateColumn F, e.rhs = false := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  by_cases h' : r.coeffs.headD false = true
  · cases hp : F.find? (fun e => e.coeffs.headD false) with
    | none => exact False.elim ((List.find?_eq_none.mp hp r hr) h')
    | some p =>
      simp only [clear,h',ite_true,Option.getD_some,h r hr,h p (List.mem_of_find?_eq_some hp)]
      rfl
  · simp only [clear,h',Bool.false_eq_true,ite_false,h r hr]

private theorem kernelStep_stops (n : ℕ) (s : System) : ((kernelStep^[n]) (true,s)).1 = true := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih []

private theorem all_false (a : List Bool) (h : true ∉ a) : a = List.replicate a.length false := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = false := by cases x <;> simp_all
    have ht : true ∉ xs := fun ht => h (List.mem_cons_of_mem x ht)
    rw [hx]
    exact congrArg (List.cons false) (ih ht)

private theorem dot_false (a : List Bool) (n : ℕ) :
    Cslib.BitString.listDot a (List.replicate n false) = false := by
  induction n generalizing a with
  | zero => simp [Cslib.BitString.listDot]
  | succ n ih =>
    cases a with
    | nil => simp [Cslib.BitString.listDot]
    | cons x xs =>
      cases x <;> simp [List.replicate_succ,Cslib.BitString.listDot_cons,ih,Bool.mul_eq_and] <;> rfl

theorem kernelNonzero_exact (n : ℕ) (F : System) (hw : Width n F)
    (hh : ∀ e ∈ F, e.rhs = false) :
    kernelNonzero ⟨n,F⟩ = true ↔
      ∃ a : List Bool, a.length = n ∧ true ∈ a ∧ Holds F a := by
  induction n generalizing F with
  | zero =>
    simp [kernelNonzero]
  | succ n ih =>
    by_cases hz : pivotMissing F = true
    · rw [kernelNonzero,Function.iterate_succ_apply]
      simp only [kernelStep,Bool.false_or,hz,ite_true,kernelStep_stops,true_iff]
      refine ⟨true :: List.replicate n false,by simp,by simp,?_⟩
      intro e he
      have hb := (pivotMissing_iff F).mp hz e he
      rw [dot_cons,hb,hh e he]
      simp [dot_false,Bool.mul_eq_and]
      rfl
    · have hn := Bool.eq_false_of_not_eq_true hz
      have hz' : ∃ p, F.find? (fun e => e.coeffs.headD false) = some p := by
        cases hf : F.find? (fun e => e.coeffs.headD false) with
        | some p => exact ⟨p,rfl⟩
        | none =>
          exact False.elim (hz ((pivotMissing_iff F).mpr fun e he =>
            Bool.eq_false_of_not_eq_true (List.find?_eq_none.mp hf e he)))
      obtain ⟨p,hp⟩ := hz'
      have hpm := List.mem_of_find?_eq_some hp
      have hpt := List.find?_some (p := fun e : Row => e.coeffs.headD false) hp
      have hmap : eliminateColumn F = F.map (clear p) := by simp only [Cslib.Complexity.XORSAT.Dense.step,hp,Option.getD_some]
      rw [kernelNonzero,Function.iterate_succ_apply]
      simp only [kernelStep,Bool.false_or,hn]
      change kernelNonzero ⟨n,eliminateColumn F⟩ = true ↔ _
      rw [ih (eliminateColumn F) (width_step hw) (homogeneous_step hh)]
      constructor
      · rintro ⟨a,ha,hnz,hs⟩
        let b := p.rhs + Cslib.BitString.listDot p.coeffs.tail a
        have hpa : Cslib.BitString.listDot p.coeffs (b :: a) = p.rhs := by
          rw [dot_cons,hpt]
          change p.rhs + Cslib.BitString.listDot p.coeffs.tail a +
            Cslib.BitString.listDot p.coeffs.tail a = p.rhs
          rw [add_assoc,BooleanRing.add_self,add_zero]
        refine ⟨b :: a,by simp [ha],List.mem_cons_of_mem _ hnz,fun e he => ?_⟩
        apply (clear_holds_iff p e ((hw e he).trans (hw p hpm).symm) b a hpt hpa).mp
        exact hs _ (hmap.symm ▸ List.mem_map.mpr ⟨e,he,rfl⟩)
      · rintro ⟨a,ha,hnz,hs⟩
        cases a with
        | nil => simp at ha
        | cons b a =>
          have hpa := hs p hpm
          refine ⟨a,by simpa only [List.length_cons,Nat.add_right_cancel_iff] using ha,?_,?_⟩
          · by_contra hnz'
            have ha' := all_false a hnz'
            have hb : b = false := by
              rw [dot_cons,hpt,hh p hpm,ha'] at hpa
              simpa [dot_false,Bool.mul_eq_and,Bool.zero_eq_false] using hpa
            rw [hb] at hnz
            exact hnz' ((List.mem_cons.mp hnz).resolve_left (by decide))
          · rw [hmap]
            intro e he
            obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
            exact (clear_holds_iff p r ((hw r hr).trans (hw p hpm).symm) b a hpt hpa).mpr (hs r hr)

end QromOT.BatchOT.Global.SimQPTExplicit
