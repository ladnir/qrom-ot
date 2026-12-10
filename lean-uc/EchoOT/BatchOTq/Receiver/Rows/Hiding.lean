module

public import EchoOT.BatchOTq.Receiver.Rows.Worlds
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# Step 4: the flight-4 activations of `Wrows R` and `Wmid R i` are close

`f4_close`: with `encS.eval = P.encLaw`, the flight-4 activation of the rows world `R` and that
of the middle world for row `i` (the tail of row `i` at `hstar` replaced by a uniform value) are
`score H T f1 i`-close in statistical distance (`Cslib.Probability.CloseTo`).

## Proof

* `samplePi_eval`: the encryption coins `samplePi S` are independent draws of `S`; so
  (`samplePi_resample`) the coin of one row may be drawn again.
* `closeTo_replace`: `RowHiding.test_le` with the indicator of an event is the statistical
  distance of one row ciphertext and its replaced version, at most `dist`.
* Averaging over `D₀, D₁` (`closeTo_bind_unif`) gives `meanD H T f1 i (hstar …) = score`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Rows

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Probability
  EchoOT.BatchOTq.Receiver.Bind

open scoped BigOperators ENNReal

local notation "𝒰" => PMF.uniformOfFintype

variable {P : Params}

/-! ### Independent draws -/

section Pi

variable {α : Type} (S : ProbComp α)

theorem sampleVec_eval : ∀ (k : ℕ) (v : Fin k → α), (sampleVec S k).eval v = ∏ j, S.eval (v j)
  | 0, v => by
    rw [show sampleVec S 0 = pure (Fin.elim0 : Fin 0 → α) from rfl, ProbComp.eval_pure,
      PMF.pure_apply, ite_eq_left (Subsingleton.elim _ _)]
    simp
  | k + 1, v => by
    have h : (sampleVec S (k + 1)).eval =
        S.eval.bind fun a => (sampleVec S k).eval.map (Fin.cons a) := by
      simp only [sampleVec, ProbComp.eval_bind, ProbComp.eval_pure]
      rfl
    rw [h, PMF.bind_apply, tsum_eq_single (v 0)]
    · rw [PMF.map_apply, tsum_eq_single (Fin.tail v)]
      · rw [ite_eq_left (Fin.cons_self_tail v).symm, sampleVec_eval k, Fin.prod_univ_succ]
        rfl
      · intro w hw
        rw [ite_eq_right]
        intro hv
        apply hw
        rw [hv, Fin.tail_cons]
    · intro a ha
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro w
      rw [ite_eq_right]
      intro hv
      apply ha
      rw [hv]
      rfl

variable {ι : Type} [Fintype ι]

/-- **The encryption coins are independent draws.** -/
theorem samplePi_eval (x : ι → α) : (samplePi S).eval x = ∏ j, S.eval (x j) := by
  have e := Fintype.equivFin ι
  simp only [samplePi, ProbComp.eval_map, PMF.map_apply]
  rw [tsum_eq_single (x ∘ (Fintype.equivFin ι).symm)]
  · rw [ite_eq_left (by funext j; simp), sampleVec_eval]
    exact Equiv.prod_comp (Fintype.equivFin ι).symm (fun j => S.eval (x j))
  · intro v hv
    rw [ite_eq_right]
    intro hx
    apply hv
    funext j
    simp [hx]

variable [DecidableEq ι] [Fintype α]

omit [Fintype α] in
/-- The product weight under an update at `i`. -/
theorem prod_update_weight (x : ι → α) (i : ι) (a : α) :
    (∏ j, S.eval (Function.update x i a j)) * S.eval (x i) = (∏ j, S.eval (x j)) * S.eval a := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => S.eval (x j)) (Finset.mem_univ i),
    Function.update_self]
  have : ∏ j ∈ Finset.univ.erase i, S.eval (Function.update x i a j) =
      ∏ j ∈ Finset.univ.erase i, S.eval (x j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]
  ring

/-- **The coin of one row can be drawn again.** -/
theorem samplePi_resample (i : ι) {β : Type} (k : (ι → α) → PMF β) :
    (samplePi S).eval.bind k =
      (samplePi S).eval.bind fun enc => S.eval.bind fun e => k (Function.update enc i e) := by
  ext b
  simp only [PMF.bind_apply, tsum_fintype, samplePi_eval, Finset.mul_sum]
  let Ψ : (ι → α) × α → (ι → α) × α := fun p => (Function.update p.1 i p.2, p.1 i)
  have hΨ : Function.Involutive Ψ := by
    intro p
    refine Prod.ext ?_ ?_
    · change Function.update (Function.update p.1 i p.2) i (p.1 i) = p.1
      rw [Function.update_idem, Function.update_eq_self]
    · change Function.update p.1 i p.2 i = p.2
      rw [Function.update_self]
  have hR : (∑ enc : ι → α, ∑ e : α, (∏ j, S.eval (enc j)) * (S.eval e *
      k (Function.update enc i e) b)) =
      ∑ p : (ι → α) × α, (∏ j, S.eval (p.1 j)) * S.eval p.2 * k (Function.update p.1 i p.2) b := by
    rw [Fintype.sum_prod_type]
    simp only [mul_assoc]
  rw [hR, ← Equiv.sum_comp (Function.Involutive.toPerm Ψ hΨ)]
  have hterm : ∀ p : (ι → α) × α, (∏ j, S.eval (((Function.Involutive.toPerm Ψ hΨ) p).1 j)) * S.eval
      ((Function.Involutive.toPerm Ψ hΨ) p).2 *
      k (Function.update ((Function.Involutive.toPerm Ψ hΨ) p).1 i
          ((Function.Involutive.toPerm Ψ hΨ) p).2) b =
      (∏ j, S.eval (p.1 j)) * S.eval p.2 * k p.1 b := by
    intro p
    change (∏ j, S.eval (Function.update p.1 i p.2 j)) * S.eval (p.1 i) *
      k (Function.update (Function.update p.1 i p.2) i (p.1 i)) b = _
    rw [prod_update_weight, Function.update_idem, Function.update_eq_self]
  simp only [hterm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : ∑ a : α, S.eval a = 1 := by
    have := S.eval.tsum_coe
    rwa [tsum_fintype] at this
  calc (∏ j, S.eval (x j)) * k x b
      = (∏ j, S.eval (x j)) * k x b * ∑ a : α, S.eval a := by rw [h1, mul_one]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring

end Pi

/-! ### Statistical distance -/

section Close

/-- **Binding with a varying distance.** -/
theorem closeTo_bind_vary {α β : Type} (μ : PMF α) {f g : α → PMF β} (ε : α → ℝ≥0∞)
    (h : ∀ a, CloseTo (f a) (g a) (ε a)) :
    CloseTo (μ.bind f) (μ.bind g) (∑' a, μ a * ε a) := fun E => by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  rw [← mul_add]
  exact mul_le_mul_right (h a E) _

/-- **Binding over a uniform draw**, with the mean distance. -/
theorem closeTo_bind_unif {α β : Type} [Fintype α] [Nonempty α] {f g : α → PMF β} (e : α → ℝ)
    (he : ∀ a, 0 ≤ e a) (h : ∀ a, CloseTo (f a) (g a) (ENNReal.ofReal (e a))) :
    CloseTo ((𝒰 α).bind f) ((𝒰 α).bind g) (ENNReal.ofReal (𝔼 a, e a)) := by
  refine (closeTo_bind_vary (𝒰 α) _ h).mono (le_of_eq ?_)
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [tsum_fintype, Fintype.expect_eq_sum_div_card, ENNReal.ofReal_div_of_pos hc,
    ENNReal.ofReal_sum_of_nonneg (fun a _ => he a), ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul,
    Finset.mul_sum]
  simp [PMF.uniformOfFintype_apply]

/-- The probability of an event, as an average of its indicator. -/
theorem toOuterMeasure_toReal {α : Type} [Fintype α] (p : PMF α) (E : Set α) [DecidablePred (· ∈ E)]
    :
    (p.toOuterMeasure E).toReal = average p (fun a => if a ∈ E then 1 else 0) := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ => ne_top_of_le_ne_top (p.apply_ne_top a)
      (Set.indicator_le_self E p a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ E <;> simp [Set.indicator, ha]

/-- **One row, hiding as a statistical distance.** -/
theorem closeTo_replace (H : RowHiding P) (encS : ProbComp P.EncCoins) (hS : encS.eval = P.encLaw)
    (A : P.RowPub) (DU : P.SharedPub) (k : ZMod 2 → P.Key) (μ : ZMod 2 → P.L)
    (D : ZMod 2 → P.Offset) (h : ZMod 2) :
    CloseTo (encS.eval.map (P.encrypt A DU k μ D))
      (encS.eval.bind fun e => (𝒰 H.Tail).map (H.replaceTail h (P.encrypt A DU k μ D e)))
      (ENNReal.ofReal (H.dist A DU k D h)) := by
  intro E
  classical
  let f : P.RowCt → ℝ := fun c => if c ∈ E then 1 else 0
  have h1 := H.test_le A DU k μ D h f (fun c => by simp only [f]; split_ifs <;> norm_num)
    (fun c => by simp only [f]; split_ifs <;> norm_num)
  have eμ : ((encS.eval.map (P.encrypt A DU k μ D)).toOuterMeasure E).toReal =
      average P.encLaw (fun e => f (P.encrypt A DU k μ D e)) := by
    rw [PMF.toOuterMeasure_map_apply, hS, toOuterMeasure_toReal]
    rfl
  have eν : ((encS.eval.bind fun e => (𝒰 H.Tail).map
      (H.replaceTail h (P.encrypt A DU k μ D e))).toOuterMeasure E).toReal =
      average P.encLaw (fun e => 𝔼 v : H.Tail, f (H.replaceTail h (P.encrypt A DU k μ D e) v)) := by
    rw [PMF.toOuterMeasure_bind_apply, hS, tsum_fintype,
      ENNReal.toReal_sum (fun e _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ e)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ E))]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply, uniform_toOuterMeasure_toReal]
    rfl
  have hab := abs_le.1 (eμ ▸ eν ▸ h1)
  have hd := H.dist_nonneg A DU k D h
  calc _ = ENNReal.ofReal ((encS.eval.map (P.encrypt A DU k μ D)).toOuterMeasure E).toReal :=
        (ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ E)).symm
    _ ≤ ENNReal.ofReal (((encS.eval.bind fun e => (𝒰 H.Tail).map
          (H.replaceTail h (P.encrypt A DU k μ D e))).toOuterMeasure E).toReal + H.dist A DU k D h)
              :=
        ENNReal.ofReal_le_ofReal (by linarith [hab.2])
    _ = _ := by
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hd, ENNReal.ofReal_toReal
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ E)]

end Close

/-! ### The flight-4 activation -/

section F4

variable [Nonempty P.Offset]

omit [Nonempty P.Offset] in
/-- The ciphertexts with the coin of row `i` set to `e`. -/
theorem rowsCt_update (R : Finset P.Row) (T : P.Table) (f1 : P.Flight1) (Δ₀ Γ : P.L)
    (r : P.Row → P.L) (D₀ D₁ : P.Offset) (enc : P.Row → P.EncCoins) (i : P.Row) (e : P.EncCoins) :
    rowsCt R T f1 Δ₀ Γ r D₀ D₁ (Function.update enc i e) =
      Function.update (rowsCt R T f1 Δ₀ Γ r D₀ D₁ enc) i
        (P.encrypt (T.setup i) T.shared (Sender.key T f1 i) (rowLabels R Δ₀ Γ r i)
          (P.offset D₀ D₁) e) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [rowsCt]
  · simp [rowsCt, Function.update_of_ne hj]

/-- **The flight-4 activations are close.** -/
theorem f4_close (H : RowHiding P) (encS : ProbComp P.EncCoins) (hS : encS.eval = P.encLaw)
    (e0 : P.Row → P.EncCoins) (R : Finset P.Row) (i : P.Row) (s : RState P) (f1 : P.Flight1)
    (ρ : P.Seed) :
    CloseTo (lazyF4 e0 (rowsCts encS R) s f1 ρ).eval (lazyF4 e0 (midCts encS H R i) s f1 ρ).eval
      (ENNReal.ofReal (score H s.T f1 i)) := by
  rw [← meanD_hstar]
  simp only [lazyF4, rowsCts, midCts, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, ProbComp.eval_map]
  refine CloseTo.bind_right _ fun r _ => ?_
  refine closeTo_bind_unif (fun D₀ => 𝔼 D₁ : P.Offset, H.dist (s.T.setup i) s.T.shared
    (Sender.key s.T f1 i) (P.offset D₀ D₁) (hstar H s.T f1 i))
    (fun D₀ => Finset.expect_nonneg fun _ _ => H.dist_nonneg _ _ _ _ _) fun D₀ => ?_
  refine closeTo_bind_unif (fun D₁ => H.dist (s.T.setup i) s.T.shared
    (Sender.key s.T f1 i) (P.offset D₀ D₁) (hstar H s.T f1 i))
    (fun D₁ => H.dist_nonneg _ _ _ _ _) fun D₁ => ?_
  refine CloseTo.bind_left ?_ _
  set ct := rowsCt R s.T f1 (s.coins.Δ₀.1 + s.T.gamma ρ) (s.T.gamma ρ) r D₀ D₁ with hct
  set encI : P.EncCoins → P.RowCt := fun e => P.encrypt (s.T.setup i) s.T.shared
    (Sender.key s.T f1 i) (rowLabels R (s.coins.Δ₀.1 + s.T.gamma ρ) (s.T.gamma ρ) r i)
    (P.offset D₀ D₁) e with hencI
  have hL : (samplePi encS).eval.map ct = (samplePi encS).eval.bind fun enc =>
      (encS.eval.map encI).map (Function.update (ct enc) i) := by
    change (samplePi encS).eval.bind (fun enc => PMF.pure (ct enc)) = _
    rw [samplePi_resample encS i]
    refine congrArg _ (funext fun enc => ?_)
    simp only [PMF.map_comp]
    change _ = encS.eval.bind fun e => PMF.pure _
    refine congrArg _ (funext fun e => ?_)
    rw [hct, rowsCt_update]
    rfl
  have hR : ((samplePi encS).eval.bind fun enc => (𝒰 H.Tail).bind fun v =>
      PMF.pure (Function.update (ct enc) i (H.replaceTail (hstar H s.T f1 i) (ct enc i) v))) =
      (samplePi encS).eval.bind fun enc => (encS.eval.bind fun e =>
        (𝒰 H.Tail).map (H.replaceTail (hstar H s.T f1 i) (encI e))).map
          (Function.update (ct enc) i) := by
    rw [samplePi_resample encS i]
    refine congrArg _ (funext fun enc => ?_)
    rw [PMF.map_bind]
    refine congrArg _ (funext fun e => ?_)
    rw [PMF.map_comp]
    change _ = (𝒰 H.Tail).bind fun v => PMF.pure _
    refine congrArg _ (funext fun v => ?_)
    rw [hct, rowsCt_update, Function.update_idem, Function.update_self]
    rfl
  rw [hL, hR]
  refine CloseTo.bind_right _ fun enc _ => ?_
  exact (closeTo_replace H encS hS _ _ _ _ _ _).map _

end F4

end EchoOT.BatchOTq.Receiver.Rows
