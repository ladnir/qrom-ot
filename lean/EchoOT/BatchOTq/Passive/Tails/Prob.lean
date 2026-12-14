module

public import EchoOT.BatchOTq.Passive.Outer
public import EchoOT.BatchOTq.Receiver.Rows.Hiding
public import EchoOT.BatchOT.SenderExtract

/-!
# Laws and averages for steps 3 and 4 of the passive chain

Tools on `PMF`s and finite averages, model-free, used by `Tails/Step3.lean` and `Tails/Step4.lean`.

* Uniform laws: on a pair indexed by `ZMod 2` (`uniform_pair`, from cslib's
  `uniformOfFintype_map_equiv` and `uniformOfFintype_prod`), as independent draws
  (`samplePi_uniform`), with one coordinate drawn again (`uniform_resample`), and their image by
  an onto linear map plus a constant (`uniform_map_affine`).
* `resample_mid`: a law built from three independent stages, with a function that reads the middle
  stage only through a second argument, may draw that argument afresh.
* Averages: `expect_eval`, `expect_branch`, `expect_offset_branch`, Jensen twice
  (`expect2_le_of_sq`), and the mean distances of `RowHiding`
  (`mean_one_le`, `mean_two_le`; the old `Passive/Proofs/Exact.lean` lemmas of the same names,
  reproved here; `mean_sq` averages over the key **and** the offset of the branch).

`expect_prod`, `expect_le_of_forall_le` and `sq_expect_le` are in `Common/Basic.lean`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Passive.Tails

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Probability
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)
open scoped BigOperators ENNReal

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

/-! ### Uniform laws -/

section Uniform

/-- `w ↦ (w 1, w 0)`. -/
def pairEquiv (X : Type) : (ZMod 2 → X) ≃ X × X where
  toFun w := (w 1, w 0)
  invFun p := fun a => if a = 0 then p.2 else p.1
  left_inv w := by
    funext a
    have : a = 0 ∨ a = 1 := by revert a; decide
    rcases this with rfl | rfl
    · simp
    · simp [show (1 : ZMod 2) ≠ 0 by decide]
  right_inv p := by simp [show (1 : ZMod 2) ≠ 0 by decide]

/-- **A uniform pair indexed by `ZMod 2`** is two independent uniform draws. -/
theorem uniform_pair {X β : Type} [Fintype X] [Nonempty X] (g : X → X → β) :
    (𝒰 (ZMod 2 → X)).map (fun w => g (w 0) (w 1)) =
      (𝒰 X).bind fun v1 => (𝒰 X).map fun v0 => g v0 v1 := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (pairEquiv X).symm, PMF.map_comp,
    ← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  refine congrArg _ (funext fun v1 => ?_)
  rw [PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun v0 => ?_)
  simp [pairEquiv, show (1 : ZMod 2) ≠ 0 by decide]

/-- Independent uniform draws are a uniform vector. -/
theorem samplePi_uniform {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] :
    (samplePi (ι := ι) (ProbComp.uniform α)).eval = 𝒰 (ι → α) := by
  ext x
  rw [Receiver.Rows.samplePi_eval]
  simp only [ProbComp.eval_uniform, Cslib.Probability.PMF.uniformOfFintype_apply, Finset.prod_const,
    Finset.card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]

/-- **One coordinate of a uniform vector drawn again.** -/
theorem uniform_resample {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (i : ι) {β : Type} (k : (ι → α) → PMF β) :
    (𝒰 (ι → α)).bind k =
      (𝒰 (ι → α)).bind fun f => (𝒰 α).bind fun a => k (Function.update f i a) := by
  have h := Receiver.Rows.samplePi_resample (ProbComp.uniform α) i k
  rwa [samplePi_uniform, ProbComp.eval_uniform] at h

/-- **An onto linear image of a uniform vector, shifted, is uniform.** -/
theorem uniform_map_affine {V W : Type} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype V] [Nonempty V] [Fintype W] [Nonempty W] [DecidableEq W]
    (f : V →ₗ[ZMod 2] W) (hf : Function.Surjective f) (v : W) :
    (𝒰 V).map (fun y => v + f y) = 𝒰 W := by
  classical
  ext w
  have hc := SenderExtract.fibre_card_mul f hf (w - v)
  set c := (Finset.univ.filter fun x => f x = w - v).card with hcdef
  have hfil : (Finset.univ.filter fun y => w = v + f y) =
      Finset.univ.filter fun x => f x = w - v := by
    refine Finset.filter_congr fun y _ => ?_
    constructor
    · intro h
      rw [h, add_sub_cancel_left]
    · intro h
      rw [h, add_sub_cancel]
  rw [PMF.map_apply, tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hfil,
    ← hcdef, ← hc, Nat.cast_mul]
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by
    have : 0 < c := by
      rw [hcdef]
      obtain ⟨x, hx⟩ := hf (w - v)
      exact Finset.card_pos.mpr ⟨x, by simp [hx]⟩
    exact_mod_cast this.ne'
  rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
    ENNReal.mul_inv_cancel hc0 (ENNReal.natCast_ne_top _), one_mul]

/-- **A middle stage drawn again.** If a law is three independent stages assembled by `mk`, and
`G` reads the middle stage only through its second argument, then `G d (getB d)` has the law of
`G d b` with `b` drawn afresh. -/
theorem resample_mid {X B Y D β : Type} (pre : PMF X) (μB : PMF B) (post : PMF Y)
    (mk : X → B → Y → D) (getB : D → B) (hget : ∀ x b y, getB (mk x b y) = b)
    (G : D → B → β) (hG : ∀ x b b' y z, G (mk x b y) z = G (mk x b' y) z) :
    (pre.bind fun x => μB.bind fun b => post.bind fun y => PMF.pure (mk x b y)).map
        (fun d => G d (getB d)) =
      (pre.bind fun x => μB.bind fun b => post.bind fun y => PMF.pure (mk x b y)).bind
        fun d => μB.map (G d) := by
  simp only [PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, hget]
  refine congrArg _ (funext fun x => ?_)
  calc (μB.bind fun b => post.bind fun y => PMF.pure (G (mk x b y) b))
      = post.bind (fun y => μB.bind fun b => PMF.pure (G (mk x b y) b)) := PMF.bind_comm _ _ _
    _ = μB.bind (fun _ => post.bind fun y => μB.bind fun b' => PMF.pure (G (mk x b' y) b')) :=
        (PMF.bind_const _ _).symm
    _ = _ := by
        refine congrArg _ (funext fun b => congrArg _ (funext fun y => ?_))
        refine congrArg _ (funext fun b' => ?_)
        rw [hG x b' b y b']
        rfl

end Uniform

/-! ### Finite averages -/

section Averages

/-- Only coordinate `i` of a uniform vector is used. -/
theorem expect_eval {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X] (i : ι)
    (G : X → ℝ) : 𝔼 K : ι → X, G (K i) = 𝔼 x, G x := by
  rw [Fintype.expect_equiv (Equiv.piSplitAt i fun _ => X) (fun K => G (K i)) (fun p => G p.1)
    fun _ => rfl, expect_prod]
  simp only [Fintype.expect_const]

/-- `(ZMod 2 → X) ≃ X × X`, `d ↦ (d (h + 1), d h)`. -/
def branchEquiv (X : Type) (h : ZMod 2) : (ZMod 2 → X) ≃ X × X where
  toFun d := (d (h + 1), d h)
  invFun p := fun a => if a = h then p.2 else p.1
  left_inv d := by
    funext a
    rcases zmod2_eq_or a h with rfl | rfl
    · simp
    · simp [show h + 1 ≠ h by revert h; decide]
  right_inv p := by simp [show h + 1 ≠ h by revert h; decide]

/-- A uniform pair indexed by `ZMod 2`, split into the sibling `y` and the value `x` at `h`. -/
theorem expect_branch {X : Type} [Fintype X] (h : ZMod 2) (F : (ZMod 2 → X) → ℝ) :
    𝔼 d : ZMod 2 → X, F d = 𝔼 y : X, 𝔼 x : X, F (fun a => if a = h then x else y) := by
  rw [Fintype.expect_equiv (branchEquiv X h) F
    (fun p => F (fun a => if a = h then p.2 else p.1))
    fun d => congrArg F ((branchEquiv X h).left_inv d).symm]
  exact expect_prod _

/-- The two offsets, split into the sibling `Ds` and the offset `Dh` of branch `h`. -/
theorem expect_offset_branch {P : Params} (h : ZMod 2) (F : (ZMod 2 → P.Offset) → ℝ) :
    𝔼 D₀ : P.Offset, 𝔼 D₁ : P.Offset, F (P.offset D₀ D₁) =
      𝔼 Ds : P.Offset, 𝔼 Dh : P.Offset, F (fun a => if a = h then Dh else Ds) := by
  rcases zmod2_cases h with rfl | rfl
  · rw [Finset.expect_comm]
    rfl
  · refine Finset.expect_congr rfl fun D₀ _ => Finset.expect_congr rfl fun D₁ _ => ?_
    congr 1
    funext a
    rcases zmod2_cases a with rfl | rfl
    · simp [Params.offset, show (0 : ZMod 2) ≠ 1 by decide]
    · simp [Params.offset, show (1 : ZMod 2) ≠ 0 by decide]

theorem expect2_le_of_sq {X Y : Type} [Fintype X] [Fintype Y] (g : X → Y → ℝ)
    (hg : ∀ x y, 0 ≤ g x y) {τ : ℝ} (hτ : 0 ≤ τ) (h : 𝔼 x, 𝔼 y, g x y ^ 2 ≤ τ ^ 2) :
    𝔼 x, 𝔼 y, g x y ≤ τ := by
  have h1 : (𝔼 x, 𝔼 y, g x y) ^ 2 ≤ τ ^ 2 :=
    (sq_expect_le _).trans ((Finset.expect_le_expect fun x _ => sq_expect_le (g x)).trans h)
  have h0 : 0 ≤ 𝔼 x, 𝔼 y, g x y :=
    Finset.expect_nonneg fun x _ => Finset.expect_nonneg fun y _ => hg x y
  nlinarith

variable {P : Params}

/-- **One branch, on average**: `𝔼 dist ≤ τ` over a uniform key pair and uniform offsets
(`RowHiding.mean_sq` and Jensen; `mean_sq` averages over the key and the offset of branch `h`). -/
theorem mean_one_le (H : RowHiding P) (A : P.RowPub) (DU : P.SharedPub) (h : ZMod 2) :
    𝔼 k : ZMod 2 → P.Key, 𝔼 D₀ : P.Offset, 𝔼 D₁ : P.Offset,
      H.dist A DU k (P.offset D₀ D₁) h ≤ H.τ := by
  rw [expect_branch h]
  refine expect_le_of_forall_le H.τ_nonneg fun y => ?_
  rw [Finset.expect_congr rfl fun x _ =>
    expect_offset_branch h (fun d => H.dist A DU (fun a => if a = h then x else y) d h),
    Finset.expect_comm]
  refine expect_le_of_forall_le H.τ_nonneg fun Ds => ?_
  exact expect2_le_of_sq _ (fun _ _ => H.dist_nonneg _ _ _ _ _) H.τ_nonneg (H.mean_sq A DU h y Ds)

/-- **Both branches of one row, on average**: `𝔼 (dist₀ + dist₁) ≤ 2 τ` over uniform keys (two per
row) and uniform offsets. -/
theorem mean_two_le (H : RowHiding P) (A : P.RowPub) (DU : P.SharedPub) (i : P.Row) :
    𝔼 K : P.Row → ZMod 2 → P.Key, 𝔼 D₀ : P.Offset, 𝔼 D₁ : P.Offset,
      (H.dist A DU (K i) (P.offset D₀ D₁) 0 + H.dist A DU (K i) (P.offset D₀ D₁) 1) ≤
      2 * H.τ := by
  rw [expect_eval i (fun k => 𝔼 D₀ : P.Offset, 𝔼 D₁ : P.Offset,
    (H.dist A DU k (P.offset D₀ D₁) 0 + H.dist A DU k (P.offset D₀ D₁) 1))]
  simp only [Finset.expect_add_distrib]
  linarith [mean_one_le H A DU 0, mean_one_le H A DU 1]

end Averages

end EchoOT.BatchOTq.Passive.Tails
