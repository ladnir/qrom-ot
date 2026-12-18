import QromOT.Grouped.AcceptMass

/-! # Statistical comparison of the complete corrupt-sender suffix -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape
open Cslib.Probability Cslib.Probability.PMF QromOT.BatchOTq
open scoped Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {P : Params} {S : Shape P} {d : ℕ} (M : OutputSpec P d)
  (T : S.Table) (k : S.First) (R : S.Response) (K : S.G → S.A → P.KeyCoins)
  (r : S.Receiver) (σ : P.Choice) [Nonempty P.OutSeed]

def suffixReal (b : S.G → S.A) : PMF (Option (Last P)) :=
  (𝒰 P.OutSeed).map fun u =>
    let rb := branch K {r with matrix := u} b
    (verify T rb (T ⟨.first,k⟩) R).map fun x =>
      (correct rb σ x,receive T rb σ x)

def suffixIdeal (b : S.G → S.A) : PMF (Option (Last P)) :=
  (idealThird P).map fun u =>
    (verify T (branch K r b) (T ⟨.first,k⟩) R).map fun _ =>
      lastIdeal T k R K σ b u

theorem reject (b : S.G → S.A) (h : b ∉ accepted T (T ⟨.first,k⟩) R K ∨ ¬valid R.1) :
    suffixReal T k R K r σ b = suffixIdeal T k R K r σ b := by
  unfold suffixReal suffixIdeal
  unfold valid at h
  rcases h with h|h
  · simp [verify_eq,h,PMF.map,Function.comp_def,PMF.bind_const]
  · simp [verify_eq,h,PMF.map,Function.comp_def,PMF.bind_const]

variable [Nonempty (S.G → S.A)]

def suffixLoss (S : Shape P) (d : ℕ) :=
  max (fewLoss S) (Walsh.correctionLoss S.I d)

omit [Nonempty P.OutSeed] [Nonempty (S.G → S.A)] in
theorem suffix_nonneg : 0 ≤ suffixLoss S d := le_trans (by unfold Walsh.correctionLoss; positivity) (le_max_right _ _)

include M in
theorem suffix_bound (h : ¬badPacket T K k R.1) :
    dist ((𝒰 (S.G → S.A)).bind (suffixReal T k R K r σ))
      ((𝒰 (S.G → S.A)).bind (suffixIdeal T k R K r σ)) ≤ suffixLoss S d := by
  by_cases ok : valid R.1 ∧ Nonempty (Passing T R K k)
  · obtain ⟨hv,hn⟩ := ok
    rw [pass_distance (accepted T (T ⟨.first,k⟩) R K) _ _
      (fun a ha => reject T k R K r σ a (.inl ha))]
    refine le_trans ?_ (last_bound M T k R K r σ h hv)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ (dist_map_le _ _ some)
    apply le_of_eq
    unfold valid at hv
    congr 1
    · unfold passedReal
      rw [PMF.map_bind]
      conv => rhs; simp only [PMF.map_comp]; simp only [PMF.map, Function.comp_def]; rw [PMF.bind_comm]
      refine congrArg _ (funext fun a => ?_)
      unfold suffixReal
      simp only [verify_eq, a.property, hv, implies_true, ↓reduceIte, Option.map_some]
      rfl
    · unfold passedIdeal
      rw [PMF.map_bind]
      refine congrArg _ (funext fun a => ?_)
      unfold suffixIdeal
      simp only [verify_eq,a.property,hv,implies_true,↓reduceIte,Option.map_some,PMF.map_comp]
      rfl
  have e : suffixReal T k R K r σ = suffixIdeal T k R K r σ := by
    funext b
    refine reject T k R K r σ b ?_
    exact or_iff_not_imp_left.mpr fun hb hv => ok ⟨hv,⟨⟨b,not_not.mp hb⟩⟩⟩
  rw [e,dist_self]
  exact suffix_nonneg

end QromOT.BatchOT.Grouped.Shape
