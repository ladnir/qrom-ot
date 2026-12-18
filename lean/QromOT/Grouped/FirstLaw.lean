module

public import QromOT.Grouped.FirstInverse

/-! # Joint first-message sampling law

Use random filler words in the real sample. The inverse recovers them
from the cells overwritten by the alternative sampling algorithm. No
restriction is placed on how a test uses the completed oracle table.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

open scoped BigOperators
open QromOT.BatchOTq

variable {P : Params} {S : Shape P} (r : S.Receiver)

abbrev HonestDraw (S : Shape P) :=
  S.Table × (S.G → P.Pad) × (S.G → P.Pad) × S.Bank × (S.G → P.Key)

abbrev KeyDraw (S : Shape P) := S.Table × S.First × S.Masks × S.Keys

def forward : S.HonestDraw → S.KeyDraw
  | (T,z,l,v,w) =>
    let k := first T {r with z,l}
    let u := opened k T
    (put k u T v, k, u, chosen r (allKeys T k) w)

def backward : S.KeyDraw → S.HonestDraw
  | (T,k,u,K) =>
    (program k u T (chosen r K (pub T r)), project r u, innerPads r k,
      bank k u T, project r K)

theorem unroll (hp : ∀ z : P.Pad, z + z = 0) :
    Function.LeftInverse (backward r) (forward r) := by
  rintro ⟨T,z,l,v,w⟩
  let t := {r with z,l}
  let k := first T t
  let u := opened k T
  have h : chosen r (chosen r (allKeys T k) w) (pub (put k u T v) r) = allKeys T k := by
    rw [pub_put]
    funext j
    obtain ⟨i,a⟩ := j
    by_cases e : a = r.choice i
    · subst a
      exact (show chosen r (chosen r (allKeys T k) w) (pub T r) (i,r.choice i) =
        pub T r i from by simp [chosen]).trans (selected_key T t hp i).symm
    · simp [chosen,e]
  refine Prod.ext ?_ (Prod.ext (opened_first t hp T) (Prod.ext (inner_first t T)
      (Prod.ext (bank_put k u T v) ?_)))
  · change program k u (put k u T v)
      (chosen r (chosen r (allKeys T k) w) (pub (put k u T v) r)) = T
    rw [h, program, prescribe_read, put_twice, put_bank]
  · change project r (chosen r (allKeys T k) w) = w
    funext i
    simp [project, chosen]

theorem reroll (hp : ∀ z : P.Pad, z + z = 0) :
    Function.RightInverse (backward r) (forward r) := by
  rintro ⟨T,k,u,K⟩
  let w := chosen r K (pub T r)
  let t := program k u T w
  let k' := first t (restored r k u)
  change (put k' (opened k' t) t (bank k u T),k',opened k' t,
      chosen r (allKeys t k') (project r K)) = (T,k,u,K)
  have hk : k' = k := first_program r hp T k u K
  rw [hk, show opened k t = u from opened_program k u T w]
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))
  · unfold t program
    rw [put_twice, put_bank]
  · have ha : allKeys t k = w := funext (keys_program k u T w)
    rw [ha]
    funext j
    obtain ⟨i,a⟩ := j
    by_cases e : a = r.choice i <;> simp [w, chosen, project, e]

def firstEquiv (hp : ∀ z : P.Pad, z + z = 0) : S.HonestDraw ≃ S.KeyDraw :=
  ⟨forward r, backward r, unroll r hp, reroll r hp⟩

theorem first_law (hp : ∀ z : P.Pad, z + z = 0) (f : S.Table → S.First → S.Receiver → ℝ) :
    (𝔼 T, 𝔼 z, 𝔼 l, f T (first T {r with z,l}) {r with z,l}) =
    𝔼 T, 𝔼 k, 𝔼 u, 𝔼 K, f (program k u T (chosen r K (pub T r))) k (restored r k u) := by
  let F (x : S.HonestDraw) :=
    let t := {r with z := x.2.1,l := x.2.2.1}
    f x.1 (first x.1 t) t
  have h := Fintype.expect_equiv (firstEquiv r hp).symm
    (fun x => f (program x.2.1 x.2.2.1 x.1 (chosen r x.2.2.2 (pub x.1 r)))
      x.2.1 (restored r x.2.1 x.2.2.1)) F (by
        rintro ⟨T,k,u,K⟩
        change _ = f _ (first (program k u T (chosen r K (pub T r))) (restored r k u)) _
        rw [first_program r hp]
        rfl)
  simpa only [expect_prod, F, Finset.expect_const Finset.univ_nonempty] using h.symm

end QromOT.BatchOT.Grouped.Shape
