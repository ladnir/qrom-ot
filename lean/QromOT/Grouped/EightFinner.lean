import QromOT.Grouped.EightHolder

/-! # Finner's inequality for independent uniform coordinates -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open scoped BigOperators
open Function QromOT.BatchOTq
variable {I K X : Type} [Fintype I] [DecidableEq I] [Fintype K] [Fintype X] [Nonempty X]

def refresh (i : I) (p : (I → X) × X) := (update p.1 i p.2,p.1 i)

omit [Fintype I] [Fintype X] [Nonempty X] in
theorem refresh_twice (i : I) : Involutive (refresh (X:=X) i) := by
  rintro ⟨x,y⟩
  simp [refresh]

theorem average_refresh (i : I) (f : (I → X) → ℝ) :
    (𝔼 x, 𝔼 a, f (update x i a)) = 𝔼 x, f x := by
  let e := (refresh_twice (X:=X) i).toPerm
  have h := Fintype.expect_equiv e (fun p => f (update p.1 i p.2))
    (fun p => f p.1) (fun _ => rfl)
  simpa only [expect_prod,Fintype.expect_const] using h

def LocalFactors (T : I → Finset K) (S : Finset I) (f : K → (I → X) → ℝ) :=
  ∀ k x y, (∀ i ∈ S, k ∈ T i → x i = y i) → f k x = f k y

theorem finner_aux {D : ℕ} (hd : 0 < D) (T : I → Finset K)
    (ht : ∀ i, (T i).card ≤ D) (S : Finset I)
    (f : K → (I → X) → ℝ) (hp : ∀ k x, 0 < f k x) (hl : LocalFactors T S f) :
    (𝔼 x, ∏ k, f k x)^D ≤ ∏ k, 𝔼 x, (f k x)^D := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    let y := fun _ : I => Classical.arbitrary X
    have he : ∀ x, (∏ k, f k x) = ∏ k, f k y :=
      fun x => prod_congr rfl fun k _ => hl k x y (by simp)
    have he' : ∀ k x, (f k x)^D = (f k y)^D :=
      fun k x => congrArg (· ^ D) (hl k x y (by simp))
    rw [expect_congr rfl (fun i _ => he i),Fintype.expect_const,← prod_pow]
    exact le_of_eq (prod_congr rfl fun k _ => by
      rw [expect_congr rfl (fun i _ => he' k i),Fintype.expect_const])
  | @insert i s _ ih =>
    let g := fun k x => avgRoot D (fun a => f k (update x i a))
    have hg : LocalFactors T s g := by
      intro k x y H
      unfold g
      apply congrArg (avgRoot D)
      ext a
      apply hl
      intro j hj hk
      by_cases h : j = i
      · simp [h]
      · rw [update_of_ne h, update_of_ne h]
        exact H j ((mem_insert.mp hj).resolve_left h) hk
    have hh : (𝔼 x, ∏ k, f k x) ≤ 𝔼 x, ∏ k, g k x := by
      rw [← average_refresh i (fun x => ∏ k, f k x)]
      refine expect_le_expect fun x _ => holder_step (fun k a => f k (update x i a))
        (fun _ _ => hp _ _) (T i) ?_ hd (ht i)
      intro k hk a b
      apply hl
      intro j _ hj
      have h : j ≠ i := by rintro rfl; contradiction
      rw [update_of_ne h,update_of_ne h]
    refine (pow_le_pow_left₀ (expect_nonneg fun x _ => prod_nonneg fun k _ => (hp k x).le)
      hh D).trans ((ih g (fun _ _ => exp_pos _) hg).trans ?_)
    refine le_of_eq (prod_congr rfl fun k _ => ?_)
    simp only [g,avgRoot_pow hd (fun _ => hp k _)]
    exact average_refresh i (fun x => (f k x)^D)

theorem finner {D : ℕ} (hd : 0 < D) (T : I → Finset K)
    (ht : ∀ i, (T i).card ≤ D)
    (f : K → (I → X) → ℝ) (hp : ∀ k x, 0 < f k x) (hl : LocalFactors T univ f) :
    (𝔼 x, ∏ k, f k x)^D ≤ ∏ k, 𝔼 x, (f k x)^D :=
  finner_aux hd T ht univ f hp hl

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
