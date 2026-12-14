import QromOT.Global.Authenticated.Receiver.ReplayMatch
import CslibFrontier.Probability.PMF.Pullback

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.AuthReceiverReplayMatch

open Cslib QromOT.BatchOTq AuthReceiverReplay
variable {P : Params} {Sid J σ τ : Type} [Session Sid] {R : J → Type}
  {t : Sid} {pub : σ → Bank P Sid}
  {old : ∀ j, σ → PMF (R j × σ)} {native : ∀ j, τ × Bank P Sid → PMF (R j × τ × Bank P Sid)}
  {I : σ → τ → Prop}
open Cslib.Probability.PMF (pmfPullback pmfPullback_map_fst pmfPullback_map_snd pmfPullback_support)

set_option maxHeartbeats 1200000 in
/-- Equal joint laws of the reply and a common representation give a
classical coupling. The remaining obligation is pointwise on supported
outputs with the same reply and representation. -/
def ClassicalCoupling.of_map_eq {X : J → Type}
    (source : ∀ j, σ → X j) (target : ∀ j, τ × Bank P Sid → X j)
    (hmap : ∀ j s u g d, I s u → agrees t d (pub s) g →
      (old j s).map (Prod.map id (source j)) = (native j (u,g)).map (Prod.map id (target j)))
    (hmatch : ∀ j s u g d, I s u → agrees t d (pub s) g →
      ∀ r s' u' g', (r,s') ∈ (old j s).support → (r,u',g') ∈ (native j (u,g)).support →
      source j s' = target j (u',g') →
      I s' u' ∧ (∀ i x, i ≠ t → (pub s').lookup (i,x) = (pub s).lookup (i,x)) ∧
      (∀ i x, i ≠ t → g'.lookup (i,x) = g.lookup (i,x)) ∧
      (∀ x, (pub s').lookup (t,x) = g'.lookup (t,x))) :
    ClassicalCoupling t pub old native I := by
  let coupling j s u g := pmfPullback (old j s) (native j (u,g))
    (Prod.map id (source j)) (Prod.map id (target j))
  refine ⟨fun j s u g => (coupling j s u g).map (fun (a,b) => (a.1,a.2,b.2)), ?_, ?_, ?_⟩
  · intro j s u g d hI hA
    rw [PMF.map_comp]
    exact pmfPullback_map_fst _ _ _ _ (hmap j s u g d hI hA).symm
  · intro j s u g d hI hA
    let μ := coupling j s u g
    have he := hmap j s u g d hI hA
    rw [PMF.map_comp]
    change μ.map (fun p => (p.1.1,p.2.2)) = native j (u,g)
    calc
      _ = μ.map Prod.snd := by
        refine Cslib.Probability.PMF.map_congr_on_support μ _ _ fun p hp => ?_
        have hab := pmfPullback_support he.symm hp
        have hr : p.1.1 = p.2.1 := congrArg (fun x : R j × X j => x.1) hab.2.2
        exact Prod.ext hr rfl
      _ = _ := pmfPullback_map_snd _ _ _ _
  · intro j s u g d hI hA r s' u' g' hmem
    obtain ⟨⟨a,b⟩,hp,he⟩ := (PMF.mem_support_map_iff ..).mp hmem
    rcases a with ⟨r₁,s₁⟩
    rcases b with ⟨r₂,u₂,g₂⟩
    have hab := pmfPullback_support (hmap j s u g d hI hA).symm hp
    have hr := congrArg Prod.fst hab.2.2
    have hx := congrArg Prod.snd hab.2.2
    change r₁ = r₂ at hr
    subst r₂
    cases he
    exact hmatch j s u g d hI hA _ _ _ _ hab.1 hab.2.1 hx
end QromOT.BatchOT.Global.AuthReceiverReplayMatch
