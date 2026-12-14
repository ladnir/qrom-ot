import EchoOT.Compressed.AsymCorrect38
import EchoOT.Compressed.AsymStat38

/-! Independent repetition of a bounded-test gap. -/
noncomputable section

namespace EchoOT.BatchOT.FS.Growing38.LHL

open Finset
open scoped BigOperators

theorem abs_avg_sub {I : Type} [Fintype I] [Nonempty I]
    (f g : I → ℝ) (e : ℝ) (b : ∀ i, |f i - g i| ≤ e) :
    |(𝔼 i, f i) - (𝔼 i, g i)| ≤ e := by
  rw [← expect_sub_distrib, abs_le]
  exact ⟨Finset.le_expect univ_nonempty (fun i _ => (abs_le.mp (b i)).1),
    Finset.expect_le univ_nonempty (fun i _ => (abs_le.mp (b i)).2)⟩

private theorem expect_fin_cons {A : Type} [Fintype A] {m : ℕ}
    (f : (Fin (m + 1) → A) → ℝ) :
    (𝔼 a, f a) = 𝔼 x : A, 𝔼 a : Fin m → A, f (Fin.cons x a) := by
  let split : (Fin (m + 1) → A) ≃ A × (Fin m → A) :=
    { toFun := fun a => (a 0, fun j => a j.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun a => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      right_inv := fun p => by simp }
  calc
    (𝔼 a, f a) = 𝔼 p : A × (Fin m → A), f (Fin.cons p.1 p.2) :=
      Fintype.expect_equiv split f _ fun a => (congrArg f (split.left_inv a)).symm
    _ = _ := EchoOT.BatchOTq.expect_prod _

theorem tensor {X U V : Type} [Fintype X] [Nonempty X] [Fintype U] [Nonempty U]
    [Fintype V] [Nonempty V] (g : X → U) (h : X → V) (e : ℝ)
    (gap : ∀ f : U → V → ℝ, (∀ u v, 0 ≤ f u v) → (∀ u v, f u v ≤ 1) →
      |(𝔼 x, f (g x) (h x)) - (𝔼 x, 𝔼 v, f (g x) v)| ≤ e)
    (m : ℕ) (f : (Fin m → U) → (Fin m → V) → ℝ)
    (lo : ∀ u v, 0 ≤ f u v) (hi : ∀ u v, f u v ≤ 1) :
    |(𝔼 x : Fin m → X, f (g ∘ x) (h ∘ x)) -
      (𝔼 x : Fin m → X, 𝔼 v, f (g ∘ x) v)| ≤ m * e := by
  induction m with
  | zero =>
    have eq (x : Fin 0 → X) :
        (𝔼 v : Fin 0 → V, f (g ∘ x) v) = f (g ∘ x) (h ∘ x) := by
      calc
        (𝔼 v : Fin 0 → V, f (g ∘ x) v) =
            𝔼 _v : Fin 0 → V, f (g ∘ x) (h ∘ x) := by
          congr 1
          funext v
          exact congrArg (f (g ∘ x)) (Subsingleton.elim _ _)
        _ = _ := Fintype.expect_const _
    simp only [eq, sub_self, abs_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ m ih =>
    let F (u : U) (v : V) (a : Fin m → U) (b : Fin m → V) :=
      f (Fin.cons u a) (Fin.cons v b)
    let G (u : U) (v : V) := 𝔼 x : Fin m → X, 𝔼 b : Fin m → V, F u v (g ∘ x) b
    have first :
        |(𝔼 x : X, 𝔼 a : Fin m → X, F (g x) (h x) (g ∘ a) (h ∘ a)) -
          (𝔼 x : X, G (g x) (h x))| ≤ (m : ℝ) * e :=
      abs_avg_sub _ _ _ fun x =>
        ih (F (g x) (h x)) (fun _ _ => lo _ _) (fun _ _ => hi _ _)
    have second :
        |(𝔼 x : X, G (g x) (h x)) - (𝔼 x : X, 𝔼 v : V, G (g x) v)| ≤ e :=
      gap G
        (fun _ _ => Finset.le_expect univ_nonempty fun _ _ =>
          Finset.le_expect univ_nonempty fun _ _ => lo _ _)
        (fun _ _ => Finset.expect_le univ_nonempty fun _ _ =>
          Finset.expect_le univ_nonempty fun _ _ => hi _ _)
    have comp_cons {A B : Type} (k : A → B) (x : A) (a : Fin m → A) :
        k ∘ Fin.cons x a = Fin.cons (k x) (k ∘ a) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Function.comp_def]
    rw [expect_fin_cons, expect_fin_cons]
    simp only [comp_cons]
    have real :
        (𝔼 x : X, 𝔼 a : Fin m → X, f (Fin.cons (g x) (g ∘ a)) (Fin.cons (h x) (h ∘ a))) =
          𝔼 x : X, 𝔼 a : Fin m → X, F (g x) (h x) (g ∘ a) (h ∘ a) := rfl
    have ideal :
        (𝔼 x : X, 𝔼 a : Fin m → X, 𝔼 v : Fin (m + 1) → V,
          f (Fin.cons (g x) (g ∘ a)) v) = 𝔼 x : X, 𝔼 v : V, G (g x) v := by
      simp_rw [expect_fin_cons (A := V) (m := m)]
      apply congrArg (Finset.expect Finset.univ)
      funext x
      exact Finset.expect_comm _ _ _
    rw [real, ideal, Nat.cast_succ, add_mul, one_mul]
    exact (abs_sub_le _ (𝔼 x : X, G (g x) (h x)) _).trans (add_le_add first second)

end EchoOT.BatchOT.FS.Growing38.LHL
