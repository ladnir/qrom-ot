import QromOT.Grouped.EightEdges
import QromOT.Grouped.EightWalk

/-! # Marginal law of one signed lag -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.BCH.Moment
open Real Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 2400
open Cslib QromOT.BatchOT.Grouped.Eight.Ring QromOT.BatchOTq
open scoped BigOperators Matrix
set_option synthInstance.maxSize 3000
open Fallback
open Function

variable {J : Finset Pos} {d : Lag}

theorem edge_walk {E : Finset (J × J)} (h : E ⊆ edges J d) (a x : ℝ) :
    (𝔼 b : J → Bool, exp (a*(x + ∑ e ∈ E, summand d b e)^2)) = walk a E.card x := by
  induction E using Finset.strongInductionOn generalizing x with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with e | hE
    · simp [e,walk]
    obtain ⟨e,he,hk⟩ := sink E hE h
    let F := E.erase e
    have hf : F ⊂ E := erase_ssubset he
    let u (b : J → Bool) := ∑ p ∈ F, summand d b p
    have rest (b : J → Bool) (r : Bool) :
        ∑ p ∈ F, summand d (update b e.2 r) p = u b := by
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨ne,hp'⟩ := mem_erase.mp hp
      have hn : p.2 ≠ e.2 := fun z => ne (snd_unique (h hp') (h he) z)
      rw [summand,summand,update_of_ne (hk p hp'),update_of_ne hn]
    have flip (b : J → Bool) :
        (𝔼 r, exp (a*(x + ∑ p ∈ E, summand d (update b e.2 r) p)^2)) =
          (exp (a*(x+1+u b)^2) + exp (a*(x-1+u b)^2))/2 := by
      have heq (r : Bool) : ∑ p ∈ E, summand d (update b e.2 r) p =
          polarity (b e.1) * (wrap (atPos e.1) d.val * polarity r) + u b := by
        rw [← add_sum_erase E _ he, rest, summand,update_self,update_of_ne (hk e he)]
      rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool,heq,heq,Fintype.card_bool]
      norm_num only [Nat.cast_ofNat]
      unfold wrap polarity
      norm_num
      split_ifs <;> norm_num <;> ring_nf
    rw [← average_refresh e.2,expect_congr rfl (fun b _ => flip b),← expect_div,
      expect_add_distrib]
    unfold u
    rw [ih F hf (hf.1.trans h),ih F hf (hf.1.trans h)]
    exact congrArg (fun n => walk a n x) (card_erase_add_one he)

theorem corr_walk (a : ℝ) (J : Finset Pos) (d : Lag) :
    (𝔼 b : J → Bool, exp (a*(corr (signs b) d.val)^2)) = walk a (edges J d).card 0 := by
  simp only [edge_sum]
  simpa only [zero_add] using edge_walk (J:=J) (d:=d) (Subset.refl _) a 0

end QromOT.BatchOT.Grouped.Eight.BCH.Moment
