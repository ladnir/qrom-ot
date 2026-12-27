import QromOT.Grouped.EightPublicDetach
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {S : Suite}

namespace PublicRun
open Honest
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype


open Transcript.LateSlots (Odd Tags Outputs overlay)

open QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript (avg_le)
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
open Transcript.MaskGame.Stop
open QromOT.BatchOT.Grouped.Eight.Ring
variable (T : S.Book) (s : S.TapeS) (k : S.KeysMsg)
    (u : Correction S.n) (f : S.InputPairs → S.InputPairs)

set_option exponentiation.threshold 500
def single (i : S.G) (a : Digit) :=
  average (𝒰 Shifts) (fun d => GroupLaw.error (law T k d i) a)

theorem projection (i : S.G) (a b : Digit) (j : Other) (h : sortBy b a = some j) :
    single T k i a ≤ meanError S.parity ((table T).matrix i) (table T).offset (openKeys T k i) b j := by
  rw [single,average_uniform]
  refine expect_le_expect fun d _ => ?_
  let p := coins.map (Eight.sample (fun _ : Unit => sortBy b) S.parity
    (Ring.normal ((table T).matrix i) (table T).offset (fun z => (openKeys T k i z,d z))) ((),0) ())
  let l := fun x : Eight.Info Head => (x.1,x.2.1)
  let proj := Prod.map l (id : Seed → Seed)
  have e := dist_map_le (p.map (fun z => (z.1,z.2 j)))
    (MarginalCoupling.reveal (p.map Prod.fst) (fun _ => 𝒰 Seed)) proj
  have hg : (sortBy b).symm (some j) = a := by rw [← h,Equiv.symm_apply_apply]
  unfold GroupLaw.error law
  refine le_trans (le_of_eq ?_) e
  simp only [p,proj,l,MarginalCoupling.reveal,PMF.map_comp,PMF.map_bind,Function.comp_def,
    Prod.map_apply,Eight.sample,hg,id_eq,sample]
  simp only [PMF.bind_map]
  rfl

theorem single_le (i : S.G) (a : Digit) :
    single T k i a ≤ danger i T (openKeys T k i) a + penalty ((table T).matrix i) := by
  by_cases h : Exceptional ((table T).matrix i)
  · have eq : danger i T (openKeys T k i) a = 0 := ite_eq_left h
    rw [eq,penalty,ite_eq_left h,zero_add,single,average_uniform]
    exact expect_le univ_nonempty fun _ _ => (dist_le_one ..).trans (by norm_num)
  rw [penalty,ite_eq_right h,add_zero,danger,ite_eq_right (show ¬Exceptional (T ⟨.matrix,i⟩) from h)]
  let b : Digit := a + fun _ => 1
  have ne : a ≠ b := by
    intro e
    exact zmod2_succ_ne _ (congrFun e.symm 0)
  cases hj : sortBy b a with
  | none => exact (ne ((sortBy b).injective (hj.trans (sortBy_self b).symm))).elim
  | some j =>
    refine (projection T k i a b j hj).trans ?_
    have e := max_le_at (candidate S.parity ((table T).matrix i) (table T).offset (openKeys T k i) a) b
    conv_lhs at e => unfold candidate; rw [hj]
    exact e

theorem key_mean (i : S.G) (a : Digit) :
    (𝔼 T, danger i T (openKeys T k i) a) ≤ rmsCap := by
  rw [fresh_program k]
  refine expect_le univ_nonempty fun T _ => ?_
  rw [expect_comm]
  refine expect_le univ_nonempty fun z _ => ?_
  have eq (K : S.CellKeys) : danger i (program k z T K) (openKeys (program k z T K) k i) a =
      danger i T (fun b => K (i,b)) a := by
    have hx : openKeys (program k z T K) k i = fun b => K (i,b) :=
      funext fun b => keys_program k z T K (i,b)
    rw [hx,danger,danger,program,put_other _ _ _ _ (x := ⟨.matrix,i⟩) (fun _ h => by cases h)
      (fun _ h => by cases h),put_other _ _ _ _ (x := ⟨.offset,()⟩) (fun _ h => by cases h)
      (fun _ h => by cases h)]
  simp_rw [eq]
  rw [resample (X := fun _ : S.CellIndex => Triple) (i,a)
    (fun K => danger i T (fun b => K (i,b)) a)]
  refine expect_le univ_nonempty fun K _ => ?_
  have e (x : Triple) : (fun b => Function.update K (i,a) x (i,b)) =
      Function.update (fun b => K (i,b)) a x := by
    funext b
    by_cases h : b = a <;> simp [h]
  simp_rw [e]
  have h := (sq_expect_le (fun x => danger i T (Function.update (fun b => K (i,b)) a x) a)).trans
    (danger_mean i T (fun b => K (i,b)) a)
  exact le_of_sq_le_sq h (Real.sqrt_nonneg _)

def padRate (S : Suite) : ℝ := Fintype.card S.G * (8 * (rmsCap + rareCost))

theorem charge_bound : (𝔼 T, charge T k) ≤ padRate S := by
  simp only [charge,expect_sum_comm]
  have h (i : S.G) (a : Digit) : (𝔼 T, single T k i a) ≤ rmsCap + rareCost := by
    refine (expect_le_expect fun T _ => single_le T k i a).trans ?_
    rw [expect_add_distrib]
    exact add_le_add (key_mean k i a) (penalty_mean i)
  refine (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun a _ => h i a).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,sum_const,card_univ,card_digit,nsmul_eq_mul]
  simp [padRate]

end PublicRun
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
