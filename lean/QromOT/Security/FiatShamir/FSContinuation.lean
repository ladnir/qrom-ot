import QromOT.Security.FiatShamir.FSSplice
import CslibFrontier.Probability.PMF.Expect

/-! # Distinguishing the FS correction and decoder at a submitted response

The observer can use the entire correction and payload decoder to generate a
Boolean observation. A bad output-map seed incurs a charge only on raw choices
for which the check passes. -/
noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender CorruptSender.Proofs Finset
open scoped Classical BigOperators ENNReal
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {P : Params}

private theorem avgGap {X : Type} [Fintype X] (f g w : X → ℝ)
    (h : ∀ x, |f x - g x| ≤ w x) : |(𝔼 x, f x) - (𝔼 x, g x)| ≤ 𝔼 x, w x := by
  rw [← expect_sub_distrib, abs_le]
  constructor
  · rw [← expect_neg_distrib]
    exact expect_le_expect fun x _ => (abs_le.mp (h x)).1
  · exact expect_le_expect fun x _ => (abs_le.mp (h x)).2

private theorem bitGap (p q : PMF Bool) : |(p true).toReal - (q true).toReal| ≤ 1 := by
  have hb (μ : PMF Bool) : (μ true).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) (μ.coe_le_one true)
  have hp := hb p
  have hq := hb q
  have hn := ENNReal.toReal_nonneg (a := p true)
  have hm := ENNReal.toReal_nonneg (a := q true)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- At a fixed packet and its submitted tags, the full first-response score bounds
every subsequent Boolean test of the correction and the entire payload decoder. -/
theorem decisionGap [Nonempty P.OutSeed] (cfg : SimConfig P)
    (rows : ∀ i, i ∈ cfg.rows) (solve : cfg.solve.Correct)
    (T : P.Table) (H : Hashes P) (G : P.BindTable) (d : BitVec P.wb)
    (keys : P.Packet → P.Row → ZMod 2 → P.KeyCoins) (f : P.Flight4) (σ : P.Choice)
    (test : Decision P → PMF Bool) :
    let k := keys f.1
    let V := T.viewAt f.1.1 (H.challenge (d,G f.1))
    let real := (𝒰 P.OutSeed).bind fun ab => ((𝒰 (P.Row → ZMod 2)).map
      (honestDecision T H G d k f ab σ)).bind test
    let ideal := (𝒰 P.OutSeed).bind fun ab => ((𝒰 (P.Row → ZMod 2)).bind
      (simDecision cfg T V k f ab σ)).bind test
    |(real true).toReal - (ideal true).toReal| ≤
      fullScore T keys (fun L => H.challenge (d,G L)) (some f) := by
  dsimp only
  let k := keys f.1
  let ρ := H.challenge (d,G f.1)
  let V := T.viewAt f.1.1 ρ
  by_cases mark : structuralMark T keys f.1 ρ
  · rw [fullScore, ite_eq_left mark]
    exact bitGap _ _
  rw [fullScore,ite_eq_right mark]
  rw [← expect_expect_eq_prod (fun b ab => if RankAt T ρ k b ab (some f) then (1:ℝ) else 0),
    Finset.expect_comm]
  simp only [Cslib.Probability.PMF.toReal_uniformOfFintype_bind_apply]
  apply avgGap
  intro ab
  by_cases good : ¬ StatBad V k f ab
  · rw [decisionLaw cfg rows solve T H G d k f ab σ good,sub_self,abs_zero]
    exact expect_nonneg fun _ _ => by positivity
  rw [PMF.bind_map,PMF.bind_bind]
  simp only [Cslib.Probability.PMF.toReal_uniformOfFintype_bind_apply]
  apply avgGap
  intro b
  by_cases pass : (formatsOk f.1 && passes V k f b) = true
  · have failures : ¬ ZeroEv V k f.1 ∧ ¬ SepEv V k f.1 := not_or.mp mark
    have rb : RankAt T ρ k b ab (some f) := by
      refine ⟨f,rfl,failures.1,failures.2,(passes_iff V k f b).mp (Bool.and_eq_true_iff.mp pass).2,?_⟩
      exact ((not_not.mp good).resolve_left failures.1).resolve_left failures.2
    rw [ite_eq_left rb]
    exact bitGap _ _
  have reject := rejectedDecision T H G d k f ab σ b (by simpa using pass)
  simp [simDecision,pass,reject,V,k,ρ] at *
  positivity

/-- Average over arbitrary suspended states. Only the public response space must
be finite. The two Boolean kernels may use the whole state, including quantum
advice retained by the environment. -/
theorem responseMixture {X F : Type} [Fintype F] (μ : PMF X) (record : X → F)
    (weight : F → ℝ) (hw : ∀ f, 0 ≤ weight f) (left right : X → PMF Bool)
    (point : ∀ x, |(left x true).toReal - (right x true).toReal| ≤ weight (record x)) :
    |(μ.bind left true).toReal - (μ.bind right true).toReal| ≤
      ∑ f, (μ.map record f).toReal * weight f := by
  let w (f : F) := ENNReal.ofReal (weight f)
  let z := ∑ f, μ.map record f * w f
  have finite : z ≠ ⊤ := by
    exact ENNReal.sum_ne_top.mpr fun f _ => ENNReal.mul_ne_top ((μ.map record).apply_ne_top _) ENNReal.ofReal_ne_top
  have val : z.toReal = ∑ f, (μ.map record f).toReal * weight f := by
    dsimp only [z]
    rw [ENNReal.toReal_sum (fun f _ => ENNReal.mul_ne_top ((μ.map record).apply_ne_top _) ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hw _)]
  have push : (∑' x, μ x * w (record x)) = z := by
    rw [← Cslib.Probability.PMF.tsum_map_mul,tsum_fintype]
  have one (a b : X → PMF Bool)
      (h : ∀ x, (a x true).toReal ≤ (b x true).toReal + weight (record x)) :
      (μ.bind a true).toReal ≤ (μ.bind b true).toReal + z.toReal := by
    have localLe (x : X) : a x true ≤ b x true + w (record x) := by
      have inf : b x true + w (record x) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨(b x).apply_ne_top _, ENNReal.ofReal_ne_top⟩
      apply (ENNReal.toReal_le_toReal ((a x).apply_ne_top _) inf).mp
      simpa only [ENNReal.toReal_add ((b x).apply_ne_top _) ENNReal.ofReal_ne_top,
        w, ENNReal.toReal_ofReal (hw _)] using h x
    have hb : μ.bind a true ≤ μ.bind b true + z := by
      rw [PMF.bind_apply,PMF.bind_apply,← push,← tsum_add]
      exact tsum_le_tsum fun x => (mul_le_mul_of_nonneg_left (localLe x) (bot_le : 0 ≤ μ x)).trans_eq (mul_add _ _ _)
    have hn := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(μ.bind b).apply_ne_top _,finite⟩) hb
    rwa [ENNReal.toReal_add ((μ.bind b).apply_ne_top _) finite] at hn
  have lr := one left right fun x => by have := (abs_le.mp (point x)).2; linarith
  have rl := one right left fun x => by have := (abs_le.mp (point x)).1; linarith
  rw [← val]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

/-- The no-submission case is observable on both sides. At a submission the
same private sampling law is used at both endpoints. -/
def decisionAt [Nonempty P.OutSeed] (sim : Bool) (cfg : SimConfig P) (T : P.Table)
    (H : Hashes P) (G : P.BindTable) (d : BitVec P.wb) (keys : P.Packet → P.Row → ZMod 2 → P.KeyCoins)
    (σ : P.Choice) : Option P.Flight4 → PMF (Option (Decision P))
  | none => PMF.pure none
  | some f =>
    let V := T.viewAt f.1.1 (H.challenge (d,G f.1))
    let k := keys f.1
    (𝒰 P.OutSeed).bind fun ab =>
      (if sim then (𝒰 (P.Row → ZMod 2)).bind (simDecision cfg T V k f ab σ)
       else (𝒰 (P.Row → ZMod 2)).map (honestDecision T H G d k f ab σ)).map some

/-- For a native prefix, the deferred-coin correction switch costs at most the
first-response score averaged under its exact adaptive response law. The test
has access to the suspended program, all its state, and the complete decoder. -/
theorem suspendedDecisionGap {W α Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    [Nonempty P.OutSeed] (cfg : SimConfig P) (rows : ∀ i, i ∈ cfg.rows) (solve : cfg.solve.Correct)
    (st : State P) (K : Option P.Flight1) (G : P.BindTable) (d : BitVec P.wb)
    (keys : P.Packet → P.Row → ZMod 2 → P.KeyCoins)
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α)
    (s : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) :
    let μ := ProbOracleComp.runWith (closedHandler (W ⊕ Empty))
      (Breakpoint.runUntil ((cutMachine st K).host W) firstCall Z (G,.inl st)) s
    let record := Breakpoint.exitValue (fun t : P.BindTable × CutRest P => fullResponse t.2)
      (fun l : BitVec P.wb × P.Flight4 => some l.2) (E := QPorts W (CutLend P) (CutReply P)) (α := α)
    ∀ (choice : _ → P.Choice) (test : _ → Option (Decision P) → PMF Bool),
      let obs (sim : Bool) := μ.bind fun x =>
        (decisionAt sim cfg st.T st.H G d keys (choice x) (record x.1)).bind (test x)
      |(obs false true).toReal - (obs true true).toReal| ≤
        ∑ f, (responseLaw st K Z s G f).toReal * fullScore st.T keys (fun L => st.H.challenge (d,G L)) f := by
  intro μ record choice test obs
  have marginal : μ.map (fun x => record x.1) = responseLaw st K Z s G := firstResponseLaw st K G Z s
  rw [← marginal]
  apply responseMixture
  · intro f
    cases f with
    | none => rfl
    | some f =>
      simp only [fullScore]
      split
      · norm_num
      · exact expect_nonneg fun _ _ => by positivity
  · intro x
    cases hx : record x.1 with
    | none => simp [decisionAt,fullScore]
    | some f =>
      simpa only [decisionAt, Bool.false_eq_true, ite_false, ite_true,PMF.bind_bind,PMF.bind_map,
        Function.comp_def] using
        decisionGap cfg rows solve st.T st.H G d keys f (choice x) (fun j => test x (some j))

end QromOT.BatchOT.FS
