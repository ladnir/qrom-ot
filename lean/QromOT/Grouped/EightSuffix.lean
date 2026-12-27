import QromOT.Grouped.EightLastMove

/-! # Statistical loss at the first verification -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
open Cslib.Probability Cslib.Probability.PMF Protocol Encoding.Checkpoint FS.Growing.Matrix
open scoped Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000

variable {S : Suite} {d : ℕ} (M : OutputSpec S d) (T : S.Book) (k : S.KeysMsg)
  (P : S.ReplyMsg) (K : Secrets S) (σ : Bits S.n)

def suffixReal (b : Branches S) : PMF (Option (Last S)) :=
  (𝒰 (Bits S.n)).map fun u =>
    let v := rb k K u b
    (verify (table T) S.decode (branch K v b) S.π k P).map fun x =>
      (correct v S.π S.B σ x,receive (table T) v S.π S.B σ x)

def suffixIdeal (b : Branches S) : PMF (Option (Last S)) :=
  (𝒰 (Correction S.n)).map fun u =>
    (verify (table T) S.decode (branch K (rb k K u.1 b) b) S.π k P).map fun _ =>
      lastIdeal T k P K σ b u

theorem reject (b : Branches S) (h : b ∉ accepted T k P K) :
    suffixReal T k P K σ b = suffixIdeal T k P K σ b := by
  simp [suffixReal,suffixIdeal,verify_eq,h,PMF.map,Function.comp_def,PMF.bind_const]

def suffixLoss (S : Suite) (d : ℕ) :=
  max (fewLoss S) (Walsh.correctionLoss Index d)

theorem suffix_nonneg : 0 ≤ suffixLoss S d :=
  le_trans (by unfold Walsh.correctionLoss; positivity) (le_max_right _ _)

include M in
theorem suffix_bound (h : ¬badPacket T K k P.1) :
    dist ((𝒰 (Branches S)).bind (suffixReal T k P K σ))
      ((𝒰 (Branches S)).bind (suffixIdeal T k P K σ)) ≤ suffixLoss S d := by
  by_cases ok : Nonempty (Passing T k P K)
  · have hn := ok
    rw [pass_distance (accepted T k P K) _ _
      (fun a ha => reject T k P K σ a ha)]
    refine le_trans ?_ (last_bound M T k P K σ h)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ (dist_map_le _ _ some)
    apply le_of_eq
    congr 1
    · unfold passedReal
      rw [PMF.map_bind]
      conv => rhs; simp only [PMF.map_comp]; simp only [PMF.map, Function.comp_def]; rw [PMF.bind_comm]
      refine congrArg _ (funext fun a => ?_)
      unfold suffixReal
      simp only [verify_eq, a.property, ↓reduceIte, Option.map_some]
      rfl
    · unfold passedIdeal
      rw [PMF.map_bind]
      refine congrArg _ (funext fun a => ?_)
      unfold suffixIdeal
      simp only [verify_eq,a.property,↓reduceIte,Option.map_some,PMF.map_comp]
      rfl
  have e : suffixReal T k P K σ = suffixIdeal T k P K σ := by
    funext b
    refine reject T k P K σ b ?_
    exact fun hb => ok ⟨⟨b,hb⟩⟩
  rw [e,dist_self]
  exact suffix_nonneg

include M in
theorem pointwise (z : S.Masks) (a : Encoding.Checkpoint.Request S)
    (h : ¬badPacket T K k a.1.1) :
    dist ((actualRules T k z K).map (· a)) ((idealRules T k z K).map (· a)) ≤ suffixLoss S d := by
  simp only [actualRules,idealRules,PMF.map_bind,PMF.map_comp]
  exact suffix_bound M T k a.1 K a.2 h

end QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
