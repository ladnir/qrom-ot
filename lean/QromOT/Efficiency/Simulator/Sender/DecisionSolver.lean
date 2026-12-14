import QromOT.Security.OracleSimulation.SenderReads
import QromOT.Algebra.GaussF2

namespace QromOT.BatchOT.Global.SimQPTExplicit
open QromOT.BatchOT QromOT.BatchOTq Compact CorruptSender

variable {P : Params}

/-- The simulator observes only nonemptiness of the allowed kernel. -/
theorem solver_success_iff (solve : ClassSolver P) (h : solve.Correct)
    (a : P.Check → P.Row → ZMod 2) (mask : P.Row → Bool) (eqs : P.Check → Bool) :
    (solve a mask eqs).isSome = true ↔
      ∃ w : P.Row → ZMod 2, w ≠ 0 ∧
        (∀ i, mask i = false → w i = 0) ∧ ∀ j, eqs j = true → dot (a j) w = 0 := by
  cases hs : solve a mask eqs with
  | none =>
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff,not_exists]
    rintro w ⟨hn,hm,he⟩
    exact hn ((h a mask eqs).2 hs w hm he)
  | some w =>
    simp only [Option.isSome_some,true_iff]
    exact ⟨w,(h a mask eqs).1 w hs⟩

theorem solver_success_eq (d e : ClassSolver P) (hd : d.Correct) (he : e.Correct)
    (a : P.Check → P.Row → ZMod 2) (mask : P.Row → Bool) (eqs : P.Check → Bool) :
    (d a mask eqs).isSome = (e a mask eqs).isSome := by
  have h := (solver_success_iff d hd a mask eqs).trans (solver_success_iff e he a mask eqs).symm
  generalize hd' : (d a mask eqs).isSome = b at h ⊢
  generalize he' : (e a mask eqs).isSome = c at h ⊢
  cases b <;> cases c <;> simp_all

/-- Changing the witness-producing solver preserves the original row order and
chosen difference in the explicit decision, even if the witnesses differ. -/
theorem decisionData_replace_solver (cfg : SimConfig P) (solve : ClassSolver P)
    (hcfg : cfg.solve.Correct) (hs : solve.Correct)
    (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4)
    (b : P.Row → ZMod 2) (ab : P.OutSeed) :
    decisionData {cfg with solve := solve} V k f b ab = decisionData cfg V k f b ab := by
  simp only [decisionData,findClass,solver_success_eq solve cfg.solve hs hcfg]

end QromOT.BatchOT.Global.SimQPTExplicit
