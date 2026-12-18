import QromOT.Grouped.Message
import CslibFrontier.Probability.StatisticalDistance

/-! # The correction together with every possible final answer

We compare distributions on the correction and a private function for
processing the last payload. Even an adaptive choice of that payload is
therefore covered. The probability of passing multiplies the error.
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape
open Cslib.Probability Cslib.Probability.PMF QromOT.BatchOTq
open scoped Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {P : Params} {S : Shape P} {d : ℕ} (M : OutputSpec P d)
  (T : S.Table) (k : S.First) (R : S.Response) (K : S.G → S.A → P.KeyCoins)
  (r : S.Receiver) (σ : P.Choice)

abbrev Last (P : Params) := Correction P × (Payload P → P.Output)

def lastReal (u : P.OutSeed) (b : S.G → S.A) : Last P :=
  let rb := { branch K r b with matrix := u }
  let x := labels T rb (packetChallenge T (T ⟨.first,k⟩) R) R.1
  (correct rb σ x, receive T rb σ x)

def lastIdeal (σ : P.Choice) (anchor : S.G → S.A) (u : Correction P) : Last P :=
  (u,fun Y => select (offer T (T ⟨.first,k⟩) R K anchor u Y) σ)

abbrev tiny (S : Shape P) :=
  ((Fintype.card S.A + 1)^2 / 4)^Fintype.card S.G

def fewLoss (S : Shape P) : ℝ :=
  Real.sqrt (tiny S) / Fintype.card (S.G → S.A)

variable [Nonempty P.OutSeed] [Nonempty (Passing T R K k)]

def passedReal :=
  (𝒰 P.OutSeed).bind fun u => (𝒰 (Passing T R K k)).map fun b =>
    lastReal T k R K r σ u b.val

def passedIdeal (σ : P.Choice) :=
  (𝒰 (Passing T R K k)).bind fun a =>
    (idealThird P).map (lastIdeal T k R K σ a.val)

theorem last_law (h : ¬badPacket T K k R.1) (hv : valid R.1)
    (hl : tiny S < (accepted T (T ⟨.first,k⟩) R K).card ^ 2)
    (a : Passing T R K k) :
    passedReal T k R K r σ = (realThird T k R K r σ).map (lastIdeal T k R K σ a.val) := by
  obtain ⟨hc,hs⟩ := safe T k R K h
  have ho := (offer_correct_or_small T (T ⟨.first,k⟩) R K hc hs a.val a.property).resolve_left
    (not_le.mpr hl)
  unfold passedReal realThird
  rw [PMF.map_bind]
  refine congrArg _ (funext fun u => ?_)
  rw [PMF.map_comp]
  refine congrArg (fun f : Passing T R K k → Last P => (𝒰 (Passing T R K k)).map f) ?_
  funext b
  refine Prod.ext rfl ?_
  funext Y j
  symm
  refine ho { r with matrix := u } b.val
    (labels T (branch K { r with matrix := u } b.val) (packetChallenge T (T ⟨.first,k⟩) R) R.1)
      ?_ σ Y j
  unfold valid at hv
  rw [verify_eq,ite_eq_left b.property,ite_eq_left hv]

include M in
theorem last_bound (h : ¬badPacket T K k R.1) (hv : valid R.1) :
    ((accepted T (T ⟨.first,k⟩) R K).card : ℝ) / Fintype.card (S.G → S.A) *
      dist (passedReal T k R K r σ) (passedIdeal T k R K σ) ≤
      max (fewLoss S) (Walsh.correctionLoss S.I d) := by
  by_cases small : (accepted T (T ⟨.first,k⟩) R K).card ^ 2 ≤ tiny S
  · refine le_trans ?_ (le_max_left _ _)
    refine le_trans (mul_le_mul_of_nonneg_left (dist_le_one _ _) (by positivity)) ?_
    rw [mul_one]
    exact div_le_div_of_nonneg_right ((Real.le_sqrt (by positivity) (by positivity)).mpr
      (by exact_mod_cast small)) (by positivity)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (message_bound M T k R K r σ h (lt_of_not_ge small))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [dist_comm]
  refine dist_bind_left_le_of_le _ _ _ fun a _ => ?_
  rw [last_law T k R K r σ h hv (lt_of_not_ge small) a, dist_comm]
  exact dist_map_le _ _ _

end QromOT.BatchOT.Grouped.Shape
