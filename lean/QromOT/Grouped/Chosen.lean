module

public import QromOT.Grouped.Hidden

/-! # The simulator needs only the ideal selected payloads -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Hidden
open QromOT.BatchOTq
open QromOT.BatchOTq.Receiver.HiddenSpike (lam_self lam_succ)
open scoped Classical BigOperators

variable {P : Params} {S : Shape P} (T : S.Table) (s : S.Sender) (δ : Odd P)
  (u : Correction P) (M : P.Pairs) (noise : Masks P)

def z (j : Fin P.n) := mix (P.outRow u.1 j) s.base

def other (j : Fin P.n) : S.Address :=
  ⟨.output,s.finalSalt,j,P.π (z s u j) + 1,z s u j + δ.val⟩

def outputs : Slice S.Value (Fin P.n) P.M where
  cell := ⟨other s δ u, by
    intro i j e
    simp only [other,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq] at e
    exact e.2.2.1⟩
  code _ := Equiv.refl _

def padValue (j : Fin P.n) := noise j - M j (recover s u j + 1)

def hiddenPayload (v : P.Output) : Payload P :=
  (s.finalSalt,fun j h => if h = recover s u j then
    v j + output T s.finalSalt j (P.π (z s u j)) (z s u j) else noise j)

theorem agrees :
    send ((outputs s δ u).write T (padValue s u M noise)) s M δ.val u =
      hiddenPayload T s u noise (fun j => M j (recover s u j)) := by
  refine Prod.ext rfl ?_
  funext j h
  change M j h + output _ s.finalSalt j (h + u.2 j)
      (lam P.π δ.val (h + u.2 j) (z s u j)) =
    if h = recover s u j then M j (recover s u j) +
      output T s.finalSalt j (P.π (z s u j)) (z s u j) else noise j
  have e : recover s u j + u.2 j = P.π (z s u j) := by
    simp [recover,z,add_comm (u.2 j),add_assoc,zmod2_add_self]
  rcases zmod2_eq_or h (recover s u j) with rfl | rfl
  · rw [e,lam_self,ite_eq_left rfl]
    refine congrArg _ ?_
    unfold output
    apply Slice.miss
    intro i h
    simp only [outputs,Function.Embedding.coeFn_mk,other,Sigma.mk.injEq,heq_eq_eq,
      Prod.mk.injEq] at h
    obtain ⟨-, -,rfl,h,-⟩ := h
    exact zmod2_succ_ne _ h
  · rw [add_right_comm (recover s u j),e,lam_succ,ite_eq_right (zmod2_succ_ne _)]
    have key : output ((outputs s δ u).write T (padValue s u M noise)) s.finalSalt j
        (P.π (z s u j) + 1) (z s u j + δ.val) = padValue s u M noise j :=
      (outputs s δ u).at_cell T _ j
    rw [key,padValue,add_sub_cancel]

def shift : Equiv.Perm (Masks P) := Equiv.subRight (fun j => M j (recover s u j + 1))

theorem output_mean (f : S.Table → ℝ) :
    (𝔼 T, f T) = 𝔼 T, 𝔼 noise, f ((outputs s δ u).write T (padValue s u M noise)) := by
  rw [Slice.resample (outputs s δ u) (fun T _ => f T)]
  refine Finset.expect_congr rfl fun _ _ =>
    (Fintype.expect_equiv (shift s u M) _ _ (fun _ => rfl)).symm

end QromOT.BatchOT.Grouped.Shape.Hidden
