import QromOT.Grouped.IdealTrial


/-! # The two statistical comparisons on the full tape distribution -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Checkpoint
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  (E : S.Encoding Sid) (sid : Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
  (T : S.Table) (k : S.First) (z : S.Masks) (K : S.G → S.A → P.KeyCoins)
  (g : GlobalState S Sid)

open FS General.Realization.AsymFS

theorem bool_event (p q : PMF Bool) :
    |(p true).toReal - (q true).toReal| ≤ dist p q := by
  have h := sum_toReal p
  have h' := sum_toReal q
  rw [Fintype.sum_bool] at h h'
  rw [dist_eq,Fintype.sum_bool,show (p false).toReal - (q false).toReal =
    -((p true).toReal - (q true).toReal) by linarith,abs_neg]
  linarith

variable [Fintype Sid] [∀ x, Nonempty (S.Value x)] [Nonempty S.D]
    [Nonempty (S.G → S.A)] [Nonempty P.OutSeed]
    (key : ProbComp P.KeyCoins) (r : S.Receiver) (D : Translation S)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)

def postTrial (delayed : Bool) :=
  trial key (fun b t c a m => early E sid Y ρ t a m c r b delayed)

omit [Fintype Sid] [∀ x, Nonempty (S.Value x)] in
theorem draw_last (B : Base S Sid) (delayed : Bool) :
    ((𝒰 S.First).bind fun a => (𝒰 S.Masks).bind fun m =>
      early E sid Y ρ T a m K r B delayed) =
    ((𝒰 (S.G → S.A)).bind fun b => (idealThird P).bind fun u =>
      drawn E sid Y ρ T K (ambient sid B)
        (fun a m => simulated (patched T a m K) a K r b u) delayed) := by
  simp only [early,idealRules,PMF.bind_bind,PMF.bind_map,drawn,Function.comp_def]
  rw [← bind_comm_two (𝒰 (S.G → S.A))]
  exact congrArg _ (funext fun _ => (bind_comm_two ..).symm)

include D hq in
theorem trial_write :
    |(postTrial E sid Y ρ key r false true).toReal -
      (postTrial E sid Y ρ key r true true).toReal| ≤
      Q * 2 / √(Fintype.card P.Pad) := by
  unfold postTrial trial
  refine common _ fun B => common _ fun U => common _ fun y => ?_
  rw [draw_last,draw_last]
  exact common _ fun b => common _ fun u => write_loss E sid Y ρ U (Function.curry y)
    (ambient sid B) D (fun a m => simulated (patched U a m (Function.curry y)) a
      (Function.curry y) r b u) hq

def priorTrial :=
  trial key (fun b t c a m => before E sid Y ρ t a m c r b)

variable {d : ℕ} (M : OutputSpec P d)
  [Nonempty P.Seed] [Nonempty (CheckSlice P)]

include M hq in
theorem trial_check {sec : ℕ}
    (b : CountBudget sec (Fintype.card P.Seed) (Fintype.card (Dig P)) (Fintype.card S.Pattern))
    (hrate : ∀ v : S.Pattern, b.sliceDen * (univ.filter (badSlice v)).card ≤
      b.sliceNum * Fintype.card (CheckSlice P)) :
    |(priorTrial E sid Y ρ key r true).toReal -
      (postTrial E sid Y ρ key r false true).toReal| ≤
        ((2 * (Q : ℝ) + 1)^2 + 2) / (2 : ℝ)^sec + suffixLoss S d := by
  unfold priorTrial postTrial trial
  refine common _ fun B => ?_
  conv => lhs; arg 1; lhs; rw [PMF.bind_comm]
  conv => lhs; arg 1; rhs; rw [PMF.bind_comm]
  refine common _ fun y => ?_
  conv => lhs; arg 1; lhs; rw [bind_comm_two]
  conv => lhs; arg 1; rhs; rw [bind_comm_two]
  refine common _ fun a => common _ fun m => ?_
  have h := verify_bound E sid a m (Function.curry y) r M Y (ambient sid B) ρ b hrate hq
  exact (bool_event _ _).trans h

end Checkpoint
end QromOT.BatchOT.Grouped.Shape.Encoding
