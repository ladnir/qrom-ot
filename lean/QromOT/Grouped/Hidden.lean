module

public import QromOT.Grouped.Slice
public import QromOT.Grouped.Program
public import QromOT.Security.Receiver.HiddenSpike

/-! # The two hidden slots after cancellation

The unused check and output addresses determine the same odd difference
when the public view is fixed. The output addresses may depend on the
receiver's chosen matrix.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Hidden

open QromOT.BatchOTq
open QromOT.BatchOTq.Receiver.HiddenSpike (lam_self lam_succ)
open scoped Classical BigOperators

variable {P : Params} {S : Shape P}
abbrev Odd (P : Params) := {δ : P.L // P.π δ = 1}
abbrev Checks (P : Params) := P.Salt × P.Seed × P.Check
abbrev Noise (P : Params) := Checks P → ZMod 2
abbrev Masks (P : Params) := Fin P.n → P.M

variable (T : S.Table) (r : P.Row → P.L) (δ : Odd P)

def checksAt (q : Checks P) := mix (checks T q.2.1 q.2.2) r

def opposite (S : Shape P) (δ : Odd P) (Z : Checks P → P.L) (q : Checks P) : S.Address :=
  let z := Z q
  ⟨.tag,q.1,q.2.1,q.2.2,P.π z + 1,z + δ.val⟩

def tagCellsFor (S : Shape P) (δ : Odd P) (Z : Checks P → P.L) : Slice S.Value (Checks P) (ZMod 2) where
  cell := ⟨opposite S δ Z, by
    rintro ⟨η,c,j⟩ ⟨η',c',j'⟩ e
    simp only [opposite, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at e
    exact Prod.ext e.2.1 (Prod.ext e.2.2.1 e.2.2.2.1)⟩
  code _ := Equiv.refl _

def tagCells := tagCellsFor S δ (checksAt T r)

def embedded (W : Noise P) := (tagCells T r δ).write T W

theorem tag_miss (W : Noise P) {p : Purpose} (hp : p ≠ .tag) (x : S.Input p) :
    embedded T r δ W ⟨p,x⟩ = T ⟨p,x⟩ :=
  Slice.miss _ _ _ fun _ h => hp (congrArg Sigma.fst h.symm)

theorem tag_invariant (W : Noise P) :
    tagCells (embedded T r δ W) r δ = tagCells T r δ := by
  have h : checks (embedded T r δ W) = checks T := by
    funext x
    unfold checks
    rw [tag_miss _ _ _ _ (by decide : Purpose.check ≠ .tag)]
  have e : checksAt (embedded T r δ W) r = checksAt T r := by unfold checksAt; rw [h]
  unfold tagCells
  rw [e]

def tagPerm (r : P.Row → P.L) (δ : Odd P) : Equiv.Perm (S.Table × Noise P) :=
  (show Function.Involutive (fun u : S.Table × Noise P =>
     (embedded u.1 r δ u.2, (tagCells u.1 r δ).read u.1)) from by
    rintro ⟨T,W⟩
    change (embedded (embedded T r δ W) r δ ((tagCells T r δ).read T),
      (tagCells (embedded T r δ W) r δ).read (embedded T r δ W)) = _
    unfold embedded at *
    have h := tag_invariant T r δ W
    unfold embedded at h
    rw [h,Slice.overwrite,Slice.restore,Slice.read_write]).toPerm

theorem tags_mean (f : S.Table → ℝ) :
    (𝔼 T, f T) = 𝔼 T, 𝔼 W, f (embedded T r δ W) := by
  have he := Fintype.expect_equiv (tagPerm (S := S) r δ) (fun u => f (embedded u.1 r δ u.2))
    (fun u => f u.1) (fun _ => rfl)
  simp only [QromOT.BatchOTq.expect_prod,Finset.expect_const Finset.univ_nonempty] at he
  exact he.symm

theorem tag_reply (W : Noise P) (s : S.Sender) (c : P.Seed) :
    tags (embedded T s.base δ W) s c δ.val =
      fun j v =>
        let z := mix (checks T c j) s.base
        if v = P.π z then tag T s.salt c j v z else W (s.salt,c,j) := by
  funext j v
  let z := mix (checks T c j) s.base
  have hc : checks (embedded T s.base δ W) c = checks T c := by
    unfold checks
    rw [tag_miss _ _ _ _ (by decide : Purpose.check ≠ .tag)]
  unfold tags
  rw [hc]
  rcases zmod2_eq_or v (P.π z) with rfl | rfl
  · rw [lam_self]
    simp only [z,↓reduceIte]
    unfold tag embedded
    apply Slice.miss
    rintro ⟨η,ρ,l⟩ e
    simp only [tagCells, tagCellsFor, Function.Embedding.coeFn_mk, opposite,
      Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at e
    obtain ⟨-,rfl,rfl,rfl,h,-⟩ := e
    exact zmod2_succ_ne _ h
  · rw [lam_succ]
    simp only [z,zmod2_succ_ne, ↓reduceIte]
    exact (tagCells T s.base δ).at_cell T W (s.salt,c,j)

end QromOT.BatchOT.Grouped.Shape.Hidden
