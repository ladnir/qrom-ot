import QromOT.Grouped.PublicUniform
/-! # Passive tail loss averaged over independent public keys -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 340000
variable {P : Params} {S : Shape P}

namespace PublicRun
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

open QromOT.BatchOTq.Receiver.Rows

variable (H : RowHiding P) (i : S.G) (a : S.A) (T : S.Table)

theorem one_key (K : S.Keys) :
    (𝔼 x, S.rms H i T (Function.update (fun b => K (i,b)) a x) a) ≤ H.τ := by
  have h := (sq_expect_le _).trans (S.rms_mean H i T (fun b => K (i,b)) a)
  exact (le_abs_self _).trans ((Real.abs_le_sqrt h).trans_eq (Real.sqrt_sq H.τ_nonneg))

theorem key_avg :
    (𝔼 K : S.Keys, S.rms H i T (fun b => K (i,b)) a) ≤ H.τ := by
  let f := fun K : S.Keys => S.rms H i T (fun b => K (i,b)) a
  let e : Equiv.Perm (S.Keys × P.Key) :=
    (show Function.Involutive (fun p : S.Keys × P.Key =>
      (Function.update p.1 (i,a) p.2,p.1 (i,a))) from by intro p; simp).toPerm
  have he := Fintype.expect_equiv e (fun p => f (e p).1) (fun p => f p.1) (fun _ => rfl)
  simp only [expect_prod,expect_const univ_nonempty] at he
  refine he.symm.le.trans (expect_le univ_nonempty fun K _ => ?_)
  have hk (x : P.Key) : (fun b => (Function.update K (i,a) x) (i,b)) =
      Function.update (fun b => K (i,b)) a x := by
    funext b
    by_cases h : b = a <;> simp [h]
  exact (show (𝔼 x, f (Function.update K (i,a) x)) ≤ H.τ from by
    simp only [f,hk]
    exact one_key H i a T K)

def rate (S : Shape P) := (Fintype.card S.G : ℝ) * (Fintype.card S.A * H.τ)

variable (k : S.First)

theorem mean_charge [Nonempty S.Table] :
    (𝔼 T, scoreCost H T k (fun _ _ => false)) ≤ rate H S := by
  rw [fresh_program k (fun T => scoreCost H T k (fun _ _ => false))]
  refine expect_le univ_nonempty fun U _ => ?_
  rw [expect_comm]
  refine expect_le univ_nonempty fun z _ => ?_
  have he (K : S.Keys) (i : S.G) (a : S.A) :
      S.rms H i (program k z U K) (keys (program k z U K) k i) a =
      S.rms H i U (fun b => K (i,b)) a := by
    have hk : keys (program k z U K) k i = fun b => K (i,b) :=
      funext fun b => keys_program k z U K (i,b)
    rw [hk]
    unfold rms program
    rw [put_other _ _ _ _ (x := ⟨.matrix,i⟩) (fun _ h => by cases h) (fun _ h => by cases h),
        put_other _ _ _ _ (x := ⟨.shared,()⟩) (fun _ h => by cases h) (fun _ h => by cases h)]
  simp only [scoreCost,Bool.false_eq_true,↓reduceIte,he,expect_sum_comm]
  refine (sum_le_sum fun i _ => sum_le_sum fun a _ => key_avg H i a U).trans_eq ?_
  simp [rate]

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
