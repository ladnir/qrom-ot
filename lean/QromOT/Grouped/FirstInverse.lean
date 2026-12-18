module

public import QromOT.Grouped.FirstBank

/-! # Inverting the first-message experiment with independent filler cells -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape

variable {P : Params} {S : Shape P} (r : S.Receiver)

def chosen (K : S.Keys) (w : S.G → P.Key) : S.Keys :=
  fun j => if j.2 = r.choice j.1 then w j.1 else K j

def project {Y : Type} (f : S.Index → Y) (i : S.G) := f (i,r.choice i)

def innerPads (k : S.First) (i : S.G) := (S.layout.view (r.choice i) (k i).2).1

def allKeys (T : S.Table) (k : S.First) : S.Keys := fun j => keys T k j.1 j.2

theorem prescribe_read (T : S.Table) (k : S.First) :
    prescribe k (opened k T) (allKeys T k) = bank k (opened k T) T := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · exact add_sub_cancel_left _ _
  · change (k j.1).1 + (bank k (opened k T) T).2 j - (k j.1).1 = _
    exact add_sub_cancel_left _ _

theorem opened_first (hp : ∀ z : P.Pad, z + z = 0) (T : S.Table) :
    project r (opened (first T r) T) = r.z := by
  funext i
  change (S.layout.view (r.choice i) (first T r i).2).2 +
    (show P.Pad from T ⟨.inner,i,r.choice i,(first T r i).1,
      (S.layout.view (r.choice i) (first T r i).2).1⟩) = _
  let F (a : S.A) (z : P.Pad) : P.Key := T ⟨.outer,i,a,z⟩
  let H (a : S.A) (t : P.Key) (l : P.Pad) : P.Pad := T ⟨.inner,i,a,t,l⟩
  have aux (a : S.A) (l z : P.Pad) (w : P.Key) :
      S.layout.outer H (S.layout.hideKey F H a w z l) a = z := by
    simp [Layout.outer, Layout.hideKey, add_assoc, hp]
  exact aux _ _ _ _

theorem inner_first (T : S.Table) : innerPads r (first T r) = r.l := by
  funext i
  simp [innerPads, first, Layout.hideKey]

def restored (k : S.First) (z : S.Masks) : S.Receiver :=
  {r with z := project r z, l := innerPads r k}

theorem first_program (hp : ∀ z : P.Pad, z + z = 0) (T : S.Table)
    (k : S.First) (z : S.Masks) (K : S.Keys) :
    first (program k z T (chosen r K (pub T r))) (restored r k z) = k := by
  let A := chosen r K (pub T r)
  let T' := program k z T A
  have hpub : pub T' (restored r k z) = pub T r := pub_put k z T _ r
  have hin (i : S.G) :
      (show P.Pad from T' ⟨.inner,i,r.choice i,(k i).1,innerPads r k i⟩) =
        z (i,r.choice i) - mask k (i,r.choice i) :=
    put_inner k z T (prescribe k z A) (i,r.choice i)
  have hout (i : S.G) :
      (show P.Key from T' ⟨.outer,i,r.choice i,z (i,r.choice i)⟩) =
        pub T r i - (k i).1 := by
    have h := put_outer k z T (prescribe k z A) (i,r.choice i)
    exact h.trans (by simp [prescribe,A,chosen]; rfl)
  funext i
  change first T' (restored r k z) i = k i
  unfold first Layout.hideKey
  rw [hpub]
  change (pub T r i - (show P.Key from T' ⟨.outer,i,r.choice i,z (i,r.choice i)⟩),
    (S.layout.view (r.choice i)).symm (innerPads r k i,
      z (i,r.choice i) + (show P.Pad from T' ⟨.inner,i,r.choice i,
        pub T r i - (show P.Key from T' ⟨.outer,i,r.choice i,z (i,r.choice i)⟩),
        innerPads r k i⟩))) = _
  rw [hout, sub_sub_cancel, hin, ← add_sub_assoc, hp, zero_sub]
  have hneg (w : P.Pad) : -w = w := neg_eq_of_add_eq_zero_left (hp w)
  rw [hneg]
  simp [innerPads,mask]

end QromOT.BatchOT.Grouped.Shape
