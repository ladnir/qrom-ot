import QromOT.Grouped.EightMessage

/-! # Passing anchors and the entire last-message function -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
open Cslib.Probability Cslib.Probability.PMF Protocol Encoding.Checkpoint FS.Growing.Matrix
open scoped Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000

variable {S : Suite} {d : ℕ} (M : OutputSpec S d) (T : S.Book) (k : S.KeysMsg)
  (P : S.ReplyMsg) (K : Secrets S) (σ : Bits S.n)

def lastReal (u : Bits S.n) (b : Branches S) : Last S :=
  let x := selected (effective T k P K) b
  (third T k P K σ u b, receive (table T) (rb k K u b) S.π S.B σ x)

def lastIdeal (anchor : Branches S) (u : Correction S.n) : Last S :=
  (u,fun Y j => offer T k P K anchor u Y j (σ j))

variable [Nonempty (Passing T k P K)]

def passedReal :=
  (𝒰 (Bits S.n)).bind fun u => (𝒰 (Passing T k P K)).map fun b =>
    lastReal T k P K σ u b.val

def passedIdeal (σ : Bits S.n) :=
  (𝒰 (Passing T k P K)).bind fun a =>
    (𝒰 (Correction S.n)).map (lastIdeal T k P K σ a.val)

theorem last_law (h : ¬badPacket T K k P.1)
    (hl : tiny S < (accepted T k P K).card ^ 2)
    (a : Passing T k P K) :
    passedReal T k P K σ = (realThird T k P K σ).map (lastIdeal T k P K σ a.val) := by
  obtain ⟨hc,hs⟩ := safe T k P K h
  have ho := (offer_correct_or_small T k P K hc hs a.val a.property).resolve_left
    (not_le.mpr hl)
  unfold passedReal realThird
  rw [PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  rw [PMF.map_comp]
  refine congrArg (fun f : Passing T k P K → Last S => (𝒰 (Passing T k P K)).map f) ?_
  funext b
  refine Prod.ext rfl ?_
  funext Y j
  symm
  refine ho (rb k K u b.val) b.val (selected (effective T k P K) b.val) ?_ σ Y j
  rw [verify_eq,ite_eq_left b.property]

include M in
theorem last_bound (h : ¬badPacket T K k P.1) :
    ((accepted T k P K).card : ℝ) / Fintype.card (Branches S) *
      dist (passedReal T k P K σ) (passedIdeal T k P K σ) ≤
      max (fewLoss S) (Walsh.correctionLoss Index d) := by
  by_cases small : (accepted T k P K).card ^ 2 ≤ tiny S
  · refine le_trans ?_ (le_max_left _ _)
    refine le_trans (mul_le_mul_of_nonneg_left (dist_le_one _ _) (by positivity)) ?_
    rw [mul_one]
    exact div_le_div_of_nonneg_right ((Real.le_sqrt (by positivity) (by positivity)).mpr
      (by exact_mod_cast small)) (by positivity)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (message_bound M T k P K σ h (lt_of_not_ge small))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [dist_comm]
  refine dist_bind_left_le_of_le _ _ _ fun a _ => ?_
  rw [last_law T k P K σ h (lt_of_not_ge small) a, dist_comm]
  exact dist_map_le _ _ _

end QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
