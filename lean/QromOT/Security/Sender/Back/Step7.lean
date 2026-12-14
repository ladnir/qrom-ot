import QromOT.Security.Sender.Back.LazyB
import QromOT.Algebra.Sender.Proofs.BadWeightProbs
import QromOT.Algebra.Sender.Proofs.DecisionCore

/-!
# Step 7: the mixed back end and the simulator are equal in law (a kernel step)

`step7_kernel`: the `step` and `keep` hypotheses of `QMachine.run_eq_of_kernel` between the
handlers `coreHandle scfg ⟨sim, true⟩` (machine 1) and `coreHandle scfg ⟨mixed, true⟩`
(machine 2), with the kernel `μ7` and the invariant `Inv7`.

**The kernel.** After an honest acceptance (no `fin`, phase `wait6 lab` or `done o`), `μ7`
redraws the raw choice `b'` uniformly from the passing set and records the simulator's `fin`
for it: the honest correction `u(b)` (read off the stored `b`), the class `findClass … b'` and the
output labels of `b'`; the phase `wait6 lab` becomes `wait6 0`. Elsewhere `μ7` is the identity.

* At the decision (off `badAt`): the honest correction `u(b)` of a uniform passing `b` is uniform
  (`corr_uniform`, from `passing_average`), so `(u(b), b')` has the law of the simulator's
  `(u, b)` (`bind_ite_congr`).
* At flight 6: the simulator's output from `(u(b), b')` is the honest output from `b`, for every
  passing `b'` (`out_eq`, from `findClass_eq` and `PassingSet.same_class`).
* Elsewhere the activations do not read `b`, `fin` or the labels of `wait6`.
-/

namespace QromOT.BatchOTq.Sender.Back

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOT.CorruptSender
open QromOT.BatchOT.CorruptSender.Proofs
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {P : Params}

/-! ### Two facts about the passing set, off `StatBad` -/

section Facts

variable (scfg : SimConfig P) (hrows : ∀ i, i ∈ scfg.rows) (hsolve : scfg.solve.Correct)

/-- The honest correction of the raw choice `b`. -/
def uOf (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4) (ab : P.OutSeed)
    (σ : P.Choice) (b : P.Row → ZMod 2) : Fin P.n → ZMod 2 :=
  fun j => σ j + P.π (mix (P.outRow ab j) (labelsAt V k f4.1 b))

/-- The passing set. -/
def passSet (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4) :
    Finset (P.Row → ZMod 2) :=
  Finset.univ.filter fun b => passes V k f4 b = true

include hrows hsolve in
/-- **The simulator's output label is the honest one.** For passing `b`, `b'` off `StatBad`,
the label `λ_{π(y_j(b))}(y_j(b'))` of the class that `findClass` finds from `b'` is `y_j(b)`. -/
theorem out_eq (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4) (ab : P.OutSeed)
    (hbad : ¬ StatBad V k f4 ab) {b b' : P.Row → ZMod 2} (hb : passes V k f4 b = true)
    (hb' : passes V k f4 b' = true) (j : Fin P.n) :
    lam P.π ((findClass scfg V k f4 b').getD 0) (P.π (mix (P.outRow ab j) (labelsAt V k f4.1 b)))
        (mix (P.outRow ab j) (labelsAt V k f4.1 b')) =
      mix (P.outRow ab j) (labelsAt V k f4.1 b) := by
  by_cases hbb : b = b'
  · subst hbb
    simp only [lam, zmod2_add_self, zero_smul, add_zero]
  simp only [StatBad, not_or, not_exists, not_and, not_not] at hbad
  obtain ⟨hD, hsep, -⟩ := hbad
  set w : P.Row → ZMod 2 := b - b' with hw
  have hb'w : b' + w = b := add_sub_cancel b' b
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hbb
    exact ⟨i, by simpa [hw, sub_eq_zero] using hi⟩
  have hp' := (passes_iff V k f4 b').1 hb'
  have hpw := (passes_iff V k f4 (b' + w)).1 (hb'w ▸ hb)
  have hcls : ∀ i', w i' ≠ 0 → diff V k f4.1 i' = diff V k f4.1 i := fun i' h =>
    (same_class hD hsep hp' hpw hpw h hi).1
  have hodd : P.π (diff V k f4.1 i) = 1 := (same_class hD hsep hp' hpw hpw hi hi).2
  rw [findClass_eq scfg hrows hsolve V k f4 hD hsep hp' hpw hi, Option.getD_some,
    labelsAt_eq_eff, labelsAt_eq_eff, ← hb'w,
    mix_eff_add_class (P.outRow ab j) _ _ b' w hcls, lam_pi_add_smul P.π hodd]

include hrows hsolve in
/-- **The honest correction of a uniform passing choice is uniform** (off `StatBad`), from
`passing_average`. -/
theorem corr_uniform (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4)
    (ab : P.OutSeed) (σ : P.Choice) (hbad : ¬ StatBad V k f4 ab) [Nonempty (passSet V k f4)] :
    (𝒰 (passSet V k f4)).map (fun b => uOf V k f4 ab σ b.val) = 𝒰 (Fin P.n → ZMod 2) := by
  classical
  simp only [StatBad, not_or, not_exists, not_and, not_not] at hbad
  obtain ⟨hD, hsep, hr⟩ := hbad
  have hrank : ∀ bstar, Passes P.π (P.column V.checkVal) V.bit f4.2 (zeroLabel V k f4.1)
      (diff V k f4.1) bstar → ∀ v : Fin P.n → ZMod 2,
      ∃ w, Passes P.π (P.column V.checkVal) V.bit f4.2 (zeroLabel V k f4.1) (diff V k f4.1)
        (bstar + w) ∧ (fun j => dot (P.outRow ab j) w) = v := by
    intro bstar hb v
    by_contra hne
    simp only [not_exists, not_and] at hne
    exact hr ⟨bstar, hb, v, hne⟩
  have hDsel : ∀ b w i,
      Passes P.π (P.column V.checkVal) V.bit f4.2 (zeroLabel V k f4.1) (diff V k f4.1) b →
      Passes P.π (P.column V.checkVal) V.bit f4.2 (zeroLabel V k f4.1) (diff V k f4.1)
        (b + w) → w i ≠ 0 → (findClass scfg V k f4 b).getD 0 = diff V k f4.1 i := by
    intro b w i hb hw hi
    rw [findClass_eq scfg hrows hsolve V k f4 hD hsep hb hw hi]
    rfl
  have huOf : ∀ b, uOf V k f4 ab σ b = fun j =>
      σ j + P.π (mix (P.outRow ab j) (eff (zeroLabel V k f4.1) (diff V k f4.1) b)) := by
    intro b
    funext j
    rw [uOf, labelsAt_eq_eff]
  -- the count of every fibre, in `ℝ`
  have hcount : ∀ v : Fin P.n → ZMod 2,
      (((passSet V k f4).filter fun b => v = uOf V k f4 ab σ b).card : ℝ) *
        (Fintype.card (Fin P.n → ZMod 2) : ℝ) = ((passSet V k f4).card : ℝ) := by
    intro v
    have hcore := passing_average P.π (P.column V.checkVal) V.bit f4.2 (zeroLabel V k f4.1)
      (diff V k f4.1) (P.outRow ab) hD hsep hrank (fun b => (findClass scfg V k f4 b).getD 0)
      hDsel (fun b => passes V k f4 b) (passes_iff V k f4) (fun f6 : P.Flight6 => f6.2)
      (fun (_ : P.Flight6) (_ : Fin P.n) (_ : ZMod 2) (_ : P.L) => (0 : P.M)) σ
      (fun u _ => if u = v then (1 : ℝ) else 0) 0
    beta_reduce at hcore
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_boole, Finset.sum_ite,
      Finset.sum_const_zero, add_zero] at hcore
    simp only [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, nsmul_eq_mul] at hcore
    have hfil : ((Finset.univ.filter fun b => passes V k f4 b = true).filter fun b =>
        (fun j => σ j + P.π (mix (P.outRow ab j)
          (eff (zeroLabel V k f4.1) (diff V k f4.1) b))) = v) =
        (passSet V k f4).filter fun b => v = uOf V k f4 ab σ b := by
      refine Finset.filter_congr fun b _ => ?_
      rw [huOf, eq_comm]
    have hpos : (Fintype.card (Fin P.n → ZMod 2) : ℝ) ≠ 0 := by positivity
    rw [hfil] at hcore
    rw [hcore, passSet, mul_one_div, div_mul_cancel₀ _ hpos]
  ext v
  rw [PMF.map_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_coe]
  rw [Finset.sum_coe_sort (passSet V k f4) (fun b => if v = uOf V k f4 ab σ b then
      ((passSet V k f4).card : ENNReal)⁻¹ else 0), Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul]
  have hN : ((passSet V k f4).filter fun b => v = uOf V k f4 ab σ b).card *
      Fintype.card (Fin P.n → ZMod 2) = (passSet V k f4).card := by
    exact_mod_cast hcount v
  have hX0 : (passSet V k f4).card ≠ 0 :=
    Finset.card_ne_zero.mpr (Finset.nonempty_coe_sort.mp inferInstance)
  have hN0 : ((passSet V k f4).filter fun b => v = uOf V k f4 ab σ b).card ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hN
    exact hX0 hN.symm
  rw [← hN, Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hN0) (ENNReal.natCast_ne_top _), one_mul]

end Facts

/-! ### A resampling lemma -/

/-- **Resampling on a subset**: under a uniform draw, the continuation on the members of `X`
matters only through its average over a uniform member of `X`. -/
theorem bind_ite_congr {B α : Type} [Fintype B] [Nonempty B] (p : B → Bool)
    [Nonempty (Finset.univ.filter fun b => p b = true)] (K₁ K₂ g : B → PMF α)
    (h : (𝒰 (Finset.univ.filter fun b => p b = true)).bind (fun b => K₁ b.val) =
      (𝒰 (Finset.univ.filter fun b => p b = true)).bind (fun b => K₂ b.val)) :
    (𝒰 B).bind (fun b => if p b = true then K₁ b else g b) =
      (𝒰 B).bind (fun b => if p b = true then K₂ b else g b) := by
  classical
  set X := Finset.univ.filter fun b => p b = true with hX
  have hX0 : (X.card : ENNReal) ≠ 0 := by
    have : X.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_coe_sort.mp inferInstance)
    exact_mod_cast this
  ext z
  have hz := congrArg (fun q : PMF α => q z) h
  simp only [PMF.bind_apply, Cslib.Probability.PMF.uniformOfFintype_apply, tsum_fintype,
    Fintype.card_coe] at hz ⊢
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hz
  have hz' := (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_top.mpr hX0)).mp hz
  rw [Finset.sum_coe_sort X (fun b => K₁ b z), Finset.sum_coe_sort X (fun b => K₂ b z)] at hz'
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  simp only [apply_ite (fun q : PMF α => q z)]
  rw [Finset.sum_ite, Finset.sum_ite]
  rw [hz']

/-! ### The kernel -/

section Kernel

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)

/-- The view of the opening `f4` on the core's table. -/
def vw (c : Core P) (f4 : P.Flight4) : View P := c.T.viewAt f4.1.1 c.ρ

/-- The phase after the simulator's acceptance: `wait6 lab` becomes `wait6 0`. -/
def lab0 : RPhase P → RPhase P
  | .wait6 _ => .wait6 0
  | p => p

/-- After the decision: `wait6` or `done`. -/
def isPost : RPhase P → Bool
  | .wait6 _ => true
  | .done _ => true
  | _ => false

/-- Before the decision: `start`, `wait2`, `wait4`. -/
def isPre : RPhase P → Bool
  | .start => true
  | .wait2 => true
  | .wait4 _ => true
  | _ => false

/-- The simulator's core for the raw choice `b'` and the correction `u`: `b'` stored, the record
`fin` of `b'`, and the labels of `wait6` dropped. -/
def simify (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4) (ab : P.OutSeed)
    (u : Fin P.n → ZMod 2) (c : Core P) (b' : P.Row → ZMod 2) : Core P :=
  { c with
    b := some b'
    phase := lab0 c.phase
    fin := some ⟨u, (findClass scfg V k f4 b').getD 0, outLabel V k f4 b' ab⟩ }

/-- **The kernel of step 7.** After an honest acceptance (no `fin`, a phase after the decision),
redraw the raw choice uniformly from the passing set and record the simulator's `fin` with the
honest correction; elsewhere the identity. -/
noncomputable def μ7 (c : Core P) : PMF (Core P) :=
  match c.fin, c.dec, c.b, c.ab, c.σ with
  | none, some (f4, _), some b, some ab, some σ =>
    if h : isPost c.phase = true ∧ (passSet (vw c f4) c.coins f4).Nonempty then
      haveI := h.2.coe_sort
      (𝒰 (passSet (vw c f4) c.coins f4)).map fun b' =>
        simify scfg (vw c f4) c.coins f4 ab (uOf (vw c f4) c.coins f4 ab σ b) c b'.val
    else PMF.pure c
  | _, _, _, _, _ => PMF.pure c

/-- The data of an honest acceptance off `badAt`. -/
def Good (c : Core P) : Prop :=
  ∃ f4 y b ab σ, c.dec = some (f4, y) ∧ c.b = some b ∧ c.ab = some ab ∧ c.σ = some σ ∧
    ¬ StatBad (vw c f4) c.coins f4 ab ∧ passes (vw c f4) c.coins f4 b = true ∧
    ∀ lab, c.phase = .wait6 lab → lab = labelsAt (vw c f4) c.coins f4.1 b

/-- **The invariant of step 7** (on the mixed machine): before the decision, no `b` and no
`fin`; after an honest acceptance, its data. -/
def Inv7 (c : Core P) : Prop :=
  (isPre c.phase = true → c.b = none ∧ c.fin = none) ∧
    (c.fin = none → isPost c.phase = true → Good c)

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem μ7_of_not (c : Core P) (h : ¬ (c.fin = none ∧ isPost c.phase = true)) :
    μ7 scfg c = PMF.pure c := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  rcases fin with _ | fin
  · simp only [true_and] at h
    rcases dec with _ | ⟨f4, y⟩ <;> rcases b with _ | b <;> rcases ab with _ | ab <;>
      rcases σ with _ | σ <;> simp [μ7, h]
  · rcases dec with _ | ⟨f4, y⟩ <;> rcases b with _ | b <;> rcases ab with _ | ab <;>
      rcases σ with _ | σ <;> simp [μ7]

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem μ7_eq (c : Core P) {f4 : P.Flight4} {y : BitVec P.wb} {b : P.Row → ZMod 2}
    {ab : P.OutSeed} {σ : P.Choice} (hf : c.fin = none) (hd : c.dec = some (f4, y))
    (hb : c.b = some b) (hab : c.ab = some ab) (hσ : c.σ = some σ) (hp : isPost c.phase = true)
    {V : View P} {k : P.Row → ZMod 2 → P.KeyCoins} (hV : vw c f4 = V) (hk : c.coins = k)
    [Nonempty (passSet V k f4)] :
    μ7 scfg c = (𝒰 (passSet V k f4)).map fun b' =>
      simify scfg V k f4 ab (uOf V k f4 ab σ b) c b'.val := by
  subst hV hk
  have hX : (passSet (vw c f4) c.coins f4).Nonempty := Finset.nonempty_coe_sort.mp inferInstance
  obtain ⟨T, pr, vS, n, b₀, k₀, K, ρ, ab₀, σ₀, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  dsimp only at hf hd hb hab hσ hp
  subst hf hd hb hab hσ
  simp only [μ7]
  rw [dite_eq_left ⟨hp, hX⟩]

/-- The route after `simify`: flight 6 reads the labels `0`. -/
def relab : Route P → Route P
  | .f6 via _ σ f6 => .f6 via 0 σ f6
  | r => r

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem route_simify (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4)
    (ab : P.OutSeed) (u : Fin P.n → ZMod 2) (c : Core P) (b' : P.Row → ZMod 2)
    (hp : isPost c.phase = true) (nq : NetQ P) :
    route (simify scfg V k f4 ab u c b') nq = relab (route c nq) := by
  obtain ⟨T, pr, vS, n, b₀, k₀, K, ρ, ab₀, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  cases ph <;> simp only [isPost, Bool.false_eq_true] at hp
  all_goals
    cases nq with
    | deliver i =>
      simp only [route, simify, lab0]
      split_ifs
      · rcases sOut with _ | m
        · rfl
        · cases m <;> (rcases σ' with _ | σ) <;> rfl
      · rfl
    | read i => rfl
    | inject i m =>
      simp only [route, simify, lab0]
      split_ifs
      · cases m <;> (rcases σ' with _ | σ) <;> rfl
      · rfl
    | ro _ => rfl

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem upd_simify (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4)
    (ab : P.OutSeed) (u : Fin P.n → ZMod 2) (c : Core P) (b' : P.Row → ZMod 2)
    (via : Option (Flight P)) :
    upd via (simify scfg V k f4 ab u c b') = simify scfg V k f4 ab u (upd via c) b' := by
  cases via <;> rfl

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- The step after an honest acceptance, from a point law. -/
theorem post_step {β : Type} {X : Finset (P.Row → ZMod 2)} [Nonempty X] (F : X → PMF (β × Core P))
    (z₀ : β × Core P) (G : (P.Row → ZMod 2) → Core P → Core P)
    (hF : ∀ b', F b' = PMF.pure (z₀.1, G b'.val z₀.2))
    (hμ : μ7 scfg z₀.2 = (𝒰 X).map fun b' => G b'.val z₀.2) :
    (𝒰 X).bind F = (PMF.pure z₀).bind fun z => (μ7 scfg z.2).map fun s₁ => (z.1, s₁) := by
  rw [PMF.pure_bind, hμ, PMF.map_comp, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun b' => hF b')

section Post

variable (hrows : ∀ i, i ∈ scfg.rows) (hsolve : scfg.solve.Correct)

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- Flight 6 on an honest core: the honest output. -/
theorem flight6_fields (c : Core P) {b : P.Row → ZMod 2} {ab : P.OutSeed} (hf : c.fin = none)
    (hb : c.b = some b) (hab : c.ab = some ab) (lab : P.Row → P.L) (σ : P.Choice)
    (f6 : P.Flight6) : ∃ o, flight6Core c lab σ f6 = (none, { c with phase := .done o }) := by
  obtain ⟨T, pr, vS, n, b₀, k₀, K, ρ, ab₀, σ₀, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  dsimp only at hf hb hab
  subst hf hb hab
  exact ⟨_, rfl⟩

include hrows hsolve in
omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- **Flight 6 after `simify`**: the simulator's output from `(u(b), b')` is the honest output
from `b`. -/
theorem flight6_simify (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4)
    (ab : P.OutSeed) (hbad : ¬ StatBad V k f4 ab) {b b' : P.Row → ZMod 2}
    (hb : passes V k f4 b = true) (hb' : passes V k f4 b' = true) (σ : P.Choice) (c : Core P)
    (hf : c.fin = none) (hcb : c.b = some b) (hcab : c.ab = some ab) (f6 : P.Flight6) :
    flight6Core (simify scfg V k f4 ab (uOf V k f4 ab σ b) c b') 0 σ f6 =
      (none, simify scfg V k f4 ab (uOf V k f4 ab σ b)
        (flight6Core c (labelsAt V k f4.1 b) σ f6).2 b') := by
  obtain ⟨T, pr, vS, n, b₀, k₀, K, ρ, ab₀, σ₀, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  dsimp only at hf hcb hcab
  subst hf hcb hcab
  have ho : (fun j => simPairs (T.out f6.1) ((findClass scfg V k f4 b').getD 0)
      (outLabel V k f4 b' ab) (uOf V k f4 ab σ b) f6.2 j (σ j)) =
      fun j => f6.2 j (σ j) + T.out f6.1 j (σ j + (σ j + P.π (mix (P.outRow ab j)
        (labelsAt V k f4.1 b)))) (mix (P.outRow ab j) (labelsAt V k f4.1 b)) := by
    funext j
    simp only [simPairs, uOf, outLabel]
    rw [← add_assoc (σ j) (σ j), zmod2_add_self, zero_add,
      out_eq scfg hrows hsolve V k f4 ab hbad hb hb' j]
  simp only [flight6Core, simify, lab0]
  rw [ho]
  rfl

include hrows hsolve in
/-- **Every classical activation after an honest acceptance**, at the kernel. -/
theorem net_post (c : Core P) (hf : c.fin = none) (hp : isPost c.phase = true) (hg : Good c)
    (nq : NetQ P) (a : HAns P) :
    (μ7 scfg c).bind (fun s₁ => (netStepC scfg ⟨.sim, true⟩ s₁ nq a).eval) =
      (netStepC scfg ⟨.mixed, true⟩ c nq a).eval.bind fun z =>
        (μ7 scfg z.2).map fun s₁ => (z.1, s₁) := by
  obtain ⟨f4, y, b, ab, σ, hd, hb, hab, hσ, hbad, hpass, hlab⟩ := hg
  have : Nonempty (passSet (vw c f4) c.coins f4) :=
    ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpass⟩⟩⟩
  set u := uOf (vw c f4) c.coins f4 ab σ b with hu
  rw [μ7_eq scfg c hf hd hb hab hσ hp rfl rfl, PMF.bind_map, netStepC_eq_leaf]
  have hL : ((fun s₁ => (netStepC scfg ⟨.sim, true⟩ s₁ nq a).eval) ∘
      fun b' : passSet (vw c f4) c.coins f4 => simify scfg (vw c f4) c.coins f4 ab u c b'.val) =
      fun b' => (leaf scfg ⟨.sim, true⟩ (relab (route c nq))
        (simify scfg (vw c f4) c.coins f4 ab u c b'.val) a).eval := by
    funext b'
    simp only [Function.comp_apply]
    rw [netStepC_eq_leaf, route_simify scfg _ _ _ _ _ c _ hp]
  rw [hL]
  have hsame : ∀ c' : Core P, c'.fin = none → c'.dec = c.dec → c'.b = c.b → c'.ab = c.ab →
      c'.σ = c.σ → c'.T = c.T → c'.ρ = c.ρ → c'.k = c.k → isPost c'.phase = true →
      μ7 scfg c' = (𝒰 (passSet (vw c f4) c.coins f4)).map fun b' =>
        simify scfg (vw c f4) c.coins f4 ab u c' b'.val := by
    intro c' h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact μ7_eq scfg c' h1 (h2.trans hd) (h3.trans hb) (h4.trans hab) (h5.trans hσ) h9
      (by simp only [vw, h6, h7]) (show c'.coins = c.coins from
        congrArg (fun k : P.Row × ZMod 2 → P.KeyCoins => fun i a => k (i, a)) h8)
  have hfit := route_fits c nq
  revert hfit
  generalize route c nq = r
  intro hfit
  cases r with
  | stall via =>
    refine post_step scfg _ (none, upd via c)
      (fun b' s => simify scfg (vw c f4) c.coins f4 ab u s b') (fun b' => ?_) ?_
    · simp only [relab, leaf, ProbComp.eval_pure, upd_simify]
    · exact hsame _ (by cases via <;> exact hf) (by cases via <;> rfl) (by cases via <;> rfl)
        (by cases via <;> rfl) (by cases via <;> rfl) (by cases via <;> rfl)
        (by cases via <;> rfl) (by cases via <;> rfl) (by cases via <;> exact hp)
  | ret r =>
    refine post_step scfg _ (r, c) (fun b' s => simify scfg (vw c f4) c.coins f4 ab u s b')
      (fun b' => ?_) ?_
    · simp only [relab, leaf, ProbComp.eval_pure]
    · exact hsame c hf rfl rfl rfl rfl rfl rfl rfl hp
  | f1 =>
    simp only [Route.Fits] at hfit
    rw [hfit] at hp
    cases hp
  | f3 via h =>
    simp only [Route.Fits] at hfit
    rw [hfit] at hp
    cases hp
  | dec via h f4' σ' =>
    simp only [Route.Fits] at hfit
    rw [hfit.1] at hp
    cases hp
  | f6 via lab σ' f6 =>
    simp only [Route.Fits] at hfit
    obtain ⟨hph, hσ'⟩ := hfit
    rw [hσ] at hσ'
    cases hσ'
    have hf' : (upd via c).fin = none := by cases via <;> exact hf
    have hb' : (upd via c).b = some b := by cases via <;> exact hb
    have hab' : (upd via c).ab = some ab := by cases via <;> exact hab
    obtain ⟨o, ho⟩ := flight6_fields (upd via c) hf' hb' hab' lab σ f6
    have hlab' := hlab lab hph
    subst hlab'
    rw [show (leaf scfg ⟨.mixed, true⟩ (.f6 via (labelsAt (vw c f4) c.coins f4.1 b) σ f6) c a).eval
        =
        PMF.pure (none, { upd via c with phase := .done o }) by
      simp only [leaf, ProbComp.eval_pure, ho]]
    refine post_step scfg (X := passSet (vw c f4) c.coins f4) _
        (none, { upd via c with phase := .done o })
      (fun b' s => simify scfg (vw c f4) c.coins f4 ab u s b') (fun b' => ?_) ?_
    · have hpb' : passes (vw c f4) c.coins f4 b'.val = true := (Finset.mem_filter.mp b'.2).2
      simp only [relab, leaf, ProbComp.eval_pure, upd_simify]
      rw [hu, flight6_simify scfg hrows hsolve (vw c f4) c.coins f4 ab hbad hpass hpb' σ
        (upd via c) hf' hb' hab' f6, ho]
    · exact hsame _ hf' (by cases via <;> rfl) (hb'.trans hb.symm) (hab'.trans hab.symm)
        (by cases via <;> rfl)
        (by cases via <;> rfl) (by cases via <;> rfl) (by cases via <;> rfl) rfl

end Post

/-! ### The decision -/

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- A law whose outcomes have no honest acceptance is fixed by the kernel. -/
theorem bind_μ7_id {β : Type} (X : PMF (β × Core P))
    (h : ∀ z ∈ X.support, ¬ (z.2.fin = none ∧ isPost z.2.phase = true)) :
    X.bind (fun z => (μ7 scfg z.2).map fun s₁ => (z.1, s₁)) = X := by
  rw [Cslib.Probability.PMF.bind_congr_on_support X _ PMF.pure fun z hz => by
    rw [μ7_of_not scfg _ (h z hz), PMF.pure_map]]
  exact PMF.bind_pure X

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- The simulator's back end at the decision, in law. -/
theorem simDecide_eval (c₁ : Core P) (s : SimCoins P) (h : P.Flight2) (f4 : P.Flight4)
    (y : BitVec P.wb) :
    (simDecide scfg c₁ s true h f4 y).eval =
      if simAccept c₁.T s true c₁.eS (some h) (some f4) y = true then
        (𝒰 (Fin P.n → ZMod 2)).map fun u => ((some (.f5 (s.ab, u)) : NetR P),
          { c₁ with
            phase := .wait6 0
            out := some (.f5 (s.ab, u))
            fin := some ⟨u, (findClass scfg (c₁.T.viewAt f4.1.1 s.ρ) s.coins f4 s.b).getD 0,
              outLabel (c₁.T.viewAt f4.1.1 s.ρ) s.coins f4 s.b s.ab⟩ })
      else PMF.pure (none, { c₁ with phase := .aborted }) := by
  unfold simDecide
  split_ifs
  · rw [ProbComp.eval_bind, ProbComp.eval_uniform, ← PMF.bind_pure_comp]
    rfl
  · rw [ProbComp.eval_pure]

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- The honest back end at the decision. -/
theorem honestDecide_eq (c₁ : Core P) (s : SimCoins P) (h : P.Flight2) (f4 : P.Flight4)
    (σ : P.Choice) (y : BitVec P.wb) :
    honestDecide c₁ s.recv true h f4 σ y =
      if simAccept c₁.T s true c₁.eS (some h) (some f4) y = true then
        ((some (.f5 (s.ab, uOf (c₁.T.viewAt f4.1.1 s.ρ) s.coins f4 s.ab σ s.b)) : NetR P),
          { c₁ with
            phase := .wait6 (labelsAt (c₁.T.viewAt f4.1.1 s.ρ) s.coins f4.1 s.b)
            out := some (.f5 (s.ab, uOf (c₁.T.viewAt f4.1.1 s.ρ) s.coins f4 s.ab σ s.b)) })
      else (none, { c₁ with phase := .aborted }) := by
  have hst : honestState c₁.T s.recv true c₁.eS (some h) (some f4) y =
      if simAccept c₁.T s true c₁.eS (some h) (some f4) y = true then
        some (labelsAt (c₁.T.viewAt f4.1.1 s.ρ) s.coins f4.1 s.b) else none := rfl
  unfold honestDecide
  rw [hst]
  split_ifs <;> rfl

open Classical in
omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- Off `StatBad`, `core1` reads the raw choice only through the field `b`. -/
theorem core1_b (c : Core P) {ab : P.OutSeed} {f4 : P.Flight4}
    (hbad : ¬ StatBad (vw c f4) c.coins f4 ab)
    (b b' : P.Row → ZMod 2) (h : P.Flight2) (y : BitVec P.wb) :
    core1 c b' ab h f4 y = { core1 c b ab h f4 y with b := some b' } := by
  have hR : ∀ b, decide (RankAt c.T c.ρ c.coins b ab (some f4)) = false := fun b =>
    decide_eq_false fun hh => by
      obtain ⟨f4', hf', -, -, hrk⟩ := hh
      cases hf'
      exact hbad (Or.inr (Or.inr hrk.2))
  unfold core1
  rw [hR b, hR b']

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem simDecide_support (c₁ : Core P) (s : SimCoins P) (h : P.Flight2) (f4 : P.Flight4)
    (y : BitVec P.wb) :
    ∀ z ∈ (simDecide scfg c₁ s true h f4 y).eval.support, ¬
        (z.2.fin = none ∧ isPost z.2.phase = true) := by
  intro z hz
  rw [simDecide_eval] at hz
  split_ifs at hz
  · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact fun hh => by simp at hh
  · rw [PMF.mem_support_pure_iff] at hz
    subst hz
    exact fun hh => by simp [isPost] at hh

/-- The simulator's acceptance with raw choice `b` and correction `u`. -/
noncomputable def accOut (c : Core P) (h : P.Flight2) (f4 : P.Flight4) (y : BitVec P.wb)
    (ab : P.OutSeed)
    (b : P.Row → ZMod 2) (u : Fin P.n → ZMod 2) : NetR P × Core P :=
  (some (.f5 (ab, u)),
    { core1 c b ab h f4 y with
      phase := .wait6 0
      out := some (.f5 (ab, u))
      fin := some ⟨u, (findClass scfg (vw c f4) c.coins f4 b).getD 0,
        outLabel (vw c f4) c.coins f4 b ab⟩ })

section Dec

variable (hrows : ∀ i, i ∈ scfg.rows) (hsolve : scfg.solve.Correct)

include hrows hsolve in
omit [Nonempty P.Table] in
/-- **The decision at the kernel**: with `b` drawn here, the simulator's decision is the mixed
decision followed by the kernel. -/
theorem decision_kernel (c : Core P) (hb : c.b = none) (hf : c.fin = none) {σ : P.Choice}
    (hσ : c.σ = some σ) (h : P.Flight2) (f4 : P.Flight4) (y : BitVec P.wb) :
    (decision scfg ⟨.sim, true⟩ c h f4 σ y).eval =
      (decision scfg ⟨.mixed, true⟩ c h f4 σ y).eval.bind fun z =>
        (μ7 scfg z.2).map fun s₁ => (z.1, s₁) := by
  classical
  rw [decision_eq, decision_eq, hb]
  simp only [ProbComp.eval_bind, PMF.bind_bind]
  rw [show (drawOpt (none : Option (P.Row → ZMod 2))).eval = 𝒰 _ by
    rw [drawOpt, ProbComp.eval_uniform]]
  rw [PMF.bind_comm (𝒰 _) (drawOpt c.ab).eval, PMF.bind_comm (𝒰 _) (drawOpt c.ab).eval]
  refine congrArg _ (funext fun ab => ?_)
  by_cases hbad : StatBad (vw c f4) c.coins f4 ab
  · refine congrArg _ (funext fun b => ?_)
    have hbA : badAt (core1 c b ab h f4 y).T (c.sc b ab) (some f4) := hbad
    simp only [backStep, ite_eq_left hbA]
    exact (bind_μ7_id scfg _ (simDecide_support scfg _ _ h f4 y)).symm
  have hnb : ∀ b, ¬ badAt (core1 c b ab h f4 y).T (c.sc b ab) (some f4) := fun b => hbad
  have hR : ∀ b, (backStep scfg ⟨.mixed, true⟩ (core1 c b ab h f4 y) (c.sc b ab) h f4 σ y).eval =
      PMF.pure (honestDecide (core1 c b ab h f4 y) (c.sc b ab).recv true h f4 σ y) := fun b => by
    simp only [backStep, ite_eq_right (hnb b), ProbComp.eval_pure]
  simp only [hR, PMF.pure_bind]
  by_cases hG : y = h ∧ formatsOk f4.1 = true ∧ c.eS = some f4.1
  swap
  · have hrej : ∀ b, simAccept (core1 c b ab h f4 y).T (c.sc b ab) true (core1 c b ab h f4 y).eS
        (some h) (some f4) y = false := by
      intro b
      rw [Bool.eq_false_iff]
      intro hacc
      simp only [simAccept, Bool.and_eq_true, decide_eq_true_eq, Bool.not_true,
        Bool.false_or] at hacc
      exact hG ⟨hacc.1.1.1, hacc.1.1.2, hacc.2⟩
    refine congrArg _ (funext fun b => ?_)
    change (simDecide scfg _ _ true h f4 y).eval = _
    rw [simDecide_eval, honestDecide_eq, hrej b, ite_eq_right Bool.false_ne_true,
      ite_eq_right Bool.false_ne_true, μ7_of_not scfg _ fun hh => by simp [isPost] at hh,
          PMF.pure_map]
  obtain ⟨rfl, hfmt, he⟩ := hG
  have hacc : ∀ b, simAccept (core1 c b ab y f4 y).T (c.sc b ab) true (core1 c b ab y f4 y).eS
      (some y) (some f4) y = passes (vw c f4) c.coins f4 b := by
    intro b
    have he' : (core1 c b ab y f4 y).eS = some f4.1 := he
    simp only [simAccept, he', decide_true, hfmt, Bool.true_and, Bool.not_true, Bool.false_or,
      Bool.and_true]
    rfl
  by_cases hX : (passSet (vw c f4) c.coins f4).Nonempty
  swap
  · have hnp : ∀ b, passes (vw c f4) c.coins f4 b = false := fun b => by
      by_contra hh
      exact hX ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hh⟩⟩
    refine congrArg _ (funext fun b => ?_)
    change (simDecide scfg _ _ true y f4 y).eval = _
    rw [simDecide_eval, honestDecide_eq, hacc b, hnp b, ite_eq_right Bool.false_ne_true,
      ite_eq_right Bool.false_ne_true, μ7_of_not scfg _ fun hh => by simp [isPost] at hh,
          PMF.pure_map]
  have : Nonempty (passSet (vw c f4) c.coins f4) := hX.coe_sort
  have : Nonempty (Finset.univ.filter fun b => passes (vw c f4) c.coins f4 b = true) :=
    hX.coe_sort
  refine (congrArg _ (funext fun b => ?_)).trans ((bind_ite_congr
    (fun b => passes (vw c f4) c.coins f4 b)
    (fun b => (𝒰 (Fin P.n → ZMod 2)).map (accOut scfg c y f4 y ab b))
    (fun b => (𝒰 (passSet (vw c f4) c.coins f4)).map fun b' =>
      accOut scfg c y f4 y ab b'.val (uOf (vw c f4) c.coins f4 ab σ b))
    (fun b => PMF.pure (none, { core1 c b ab y f4 y with phase := .aborted })) ?_).trans
    (congrArg _ (funext fun b => ?_)))
  · change (simDecide scfg _ _ true y f4 y).eval = _
    rw [simDecide_eval, hacc b]
    split_ifs <;> rfl
  · change (𝒰 (passSet (vw c f4) c.coins f4)).bind _ = (𝒰 (passSet (vw c f4) c.coins f4)).bind _
    symm
    calc (𝒰 (passSet (vw c f4) c.coins f4)).bind (fun b =>
          (𝒰 (passSet (vw c f4) c.coins f4)).map fun b' =>
            accOut scfg c y f4 y ab b'.val (uOf (vw c f4) c.coins f4 ab σ b.val))
        = (𝒰 (passSet (vw c f4) c.coins f4)).bind (fun b' =>
          (𝒰 (passSet (vw c f4) c.coins f4)).map fun b =>
            accOut scfg c y f4 y ab b'.val (uOf (vw c f4) c.coins f4 ab σ b.val)) := by
          simp only [← PMF.bind_pure_comp, Function.comp_def]
          exact PMF.bind_comm _ _ _
      _ = (𝒰 (passSet (vw c f4) c.coins f4)).bind (fun b' =>
          (𝒰 (Fin P.n → ZMod 2)).map (accOut scfg c y f4 y ab b'.val)) := by
          refine congrArg _ (funext fun b' => ?_)
          rw [show (fun b : passSet (vw c f4) c.coins f4 =>
              accOut scfg c y f4 y ab b'.val (uOf (vw c f4) c.coins f4 ab σ b.val)) =
              accOut scfg c y f4 y ab b'.val ∘ fun b => uOf (vw c f4) c.coins f4 ab σ b.val
              from rfl, ← PMF.map_comp,
            corr_uniform scfg hrows hsolve (vw c f4) c.coins f4 ab σ hbad]
  · rw [honestDecide_eq, hacc b]
    by_cases hp : passes (vw c f4) c.coins f4 b = true
    · rw [ite_eq_left hp, ite_eq_left hp]
      dsimp only
      have hμ := μ7_eq scfg
        ({ core1 c b ab y f4 y with
            phase := .wait6 (labelsAt (vw c f4) c.coins f4.1 b)
            out := some (.f5 (ab, uOf (vw c f4) c.coins f4 ab σ b)) } : Core P)
        (f4 := f4) (y := y) (b := b) (ab := ab) (V := vw c f4) (k := c.coins) hf rfl rfl rfl hσ rfl
        rfl rfl
      refine Eq.trans ?_ (congrArg (PMF.map _) hμ).symm
      rw [PMF.map_comp]
      refine congrArg (fun f => PMF.map f _) (funext fun b' => ?_)
      simp only [accOut, Function.comp_apply, simify, lab0]
      rw [core1_b c hbad b b'.val y y]
      rfl
    · rw [ite_eq_right hp, ite_eq_right hp]
      dsimp only
      rw [μ7_of_not scfg _ fun hh => by simp [isPost] at hh, PMF.pure_map]

end Dec


/-! ### Every activation -/

section Step

variable (hrows : ∀ i, i ∈ scfg.rows) (hsolve : scfg.solve.Correct)

include hrows hsolve in
/-- Every classical activation without an honest acceptance, at the kernel. -/
theorem net_pre (c : Core P) (hc : Inv7 c) (hP : ¬ (c.fin = none ∧ isPost c.phase = true))
    (nq : NetQ P) (a : HAns P) :
    (μ7 scfg c).bind (fun s₁ => (netStepC scfg ⟨.sim, true⟩ s₁ nq a).eval) =
      (netStepC scfg ⟨.mixed, true⟩ c nq a).eval.bind fun z =>
        (μ7 scfg z.2).map fun s₁ => (z.1, s₁) := by
  rw [μ7_of_not scfg c hP, PMF.pure_bind, netStepC_eq_leaf, netStepC_eq_leaf]
  have hfit := route_fits c nq
  revert hfit
  generalize route c nq = r
  intro hfit
  cases r with
  | stall via =>
    refine (bind_μ7_id scfg _ fun z hz => ?_).symm
    simp only [leaf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    cases via <;> exact hP
  | ret r =>
    refine (bind_μ7_id scfg _ fun z hz => ?_).symm
    simp only [leaf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    exact hP
  | f1 =>
    refine (bind_μ7_id scfg _ fun z hz => ?_).symm
    simp only [leaf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    exact fun hh => by simp [front1, isPost] at hh
  | f3 via h =>
    refine (bind_μ7_id scfg _ fun z hz => ?_).symm
    obtain ⟨-, -, -, hph⟩ := front3_fields (upd via c) h a.1 z hz
    exact fun hh => by rw [hph] at hh; simp [isPost] at hh
  | dec via h f4 σ =>
    obtain ⟨hph, hσ⟩ := hfit
    have hpre : isPre c.phase = true := by rw [hph]; rfl
    obtain ⟨hb, hf⟩ := hc.1 hpre
    exact decision_kernel scfg hrows hsolve (upd via c) (by cases via <;> exact hb)
      (by cases via <;> exact hf) (by cases via <;> exact hσ) h f4 a.2
  | f6 via lab σ f6 =>
    obtain ⟨hph, -⟩ := hfit
    have hfin : c.fin ≠ none := fun hf => hP ⟨hf, by rw [hph]; rfl⟩
    obtain ⟨fn, hfn⟩ := Option.ne_none_iff_exists'.mp hfin
    refine (bind_μ7_id scfg _ fun z hz => ?_).symm
    simp only [leaf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    have hu : (upd via c).fin = some fn := by cases via <;> exact hfn
    intro hh
    have h1 := hh.1
    simp [flight6Core, hu] at h1

include hrows hsolve in
/-- **Every classical activation at the kernel of step 7**, under the invariant. -/
theorem net_kernel7 (c : Core P) (hc : Inv7 c) (nq : NetQ P) (a : HAns P) :
    (μ7 scfg c).bind (fun s₁ => (netStepC scfg ⟨.sim, true⟩ s₁ nq a).eval) =
      (netStepC scfg ⟨.mixed, true⟩ c nq a).eval.bind fun z =>
        (μ7 scfg z.2).map fun s₁ => (z.1, s₁) := by
  by_cases hP : c.fin = none ∧ isPost c.phase = true
  · exact net_post scfg hrows hsolve c hP.1 hP.2 (hc.2 hP.1 hP.2) nq a
  · exact net_pre scfg hrows hsolve c hc hP nq a

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- The party input after `simify`. -/
theorem inputCore_simify (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4)
    (ab : P.OutSeed) (u : Fin P.n → ZMod 2) (c : Core P) (b' : P.Row → ZMod 2) {σ : P.Choice}
    (hσ : c.σ = some σ) (hp : isPost c.phase = true) (x : BatchInput P) :
    inputCore x (simify scfg V k f4 ab u c b') = ((inputCore x c).1, simify scfg V k f4 ab u c b') ∧
      (inputCore x c).2 = c := by
  obtain ⟨T, pr, vS, n, b₀, k₀, K, ρ, ab₀, σ₀, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  dsimp only at hσ
  subst hσ
  cases ph <;> simp only [isPost, Bool.false_eq_true] at hp <;> cases x <;> exact ⟨rfl, rfl⟩

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- The party input at the kernel, under the invariant. -/
theorem input_kernel7 (c : Core P) (hc : Inv7 c) (x : BatchInput P) :
    (μ7 scfg c).bind (fun s₁ => PMF.pure (inputCore x s₁)) =
      (PMF.pure (inputCore x c)).bind fun y => (μ7 scfg y.2).map fun s₁ => (y.1, s₁) := by
  by_cases hP : c.fin = none ∧ isPost c.phase = true
  · obtain ⟨f4, y, b, ab, σ, hd, hb, hab, hσ, hbad, hpass, -⟩ := hc.2 hP.1 hP.2
    have : Nonempty (passSet (vw c f4) c.coins f4) :=
      ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpass⟩⟩⟩
    have h2 := (inputCore_simify scfg (vw c f4) c.coins f4 ab
      (uOf (vw c f4) c.coins f4 ab σ b) c b hσ hP.2 x).2
    have hz : inputCore x c = ((inputCore x c).1, c) := Prod.ext rfl h2
    rw [μ7_eq scfg c hP.1 hd hb hab hσ hP.2 rfl rfl, PMF.bind_map, hz]
    refine post_step scfg _ ((inputCore x c).1, c)
      (fun b' s => simify scfg (vw c f4) c.coins f4 ab (uOf (vw c f4) c.coins f4 ab σ b) s b')
      (fun b' => ?_) (μ7_eq scfg c hP.1 hd hb hab hσ hP.2 rfl rfl)
    simp only [Function.comp_apply]
    rw [(inputCore_simify scfg (vw c f4) c.coins f4 ab
      (uOf (vw c f4) c.coins f4 ab σ b) c b'.val hσ hP.2 x).1]
  · rw [μ7_of_not scfg c hP, PMF.pure_bind, PMF.pure_bind]
    have hP' : ¬ ((inputCore x c).2.fin = none ∧ isPost (inputCore x c).2.phase = true) := by
      obtain ⟨T, pr, vS, n, b₀, k₀, K, ρ, ab₀, σ₀, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ :=
          c
      cases x <;> (rcases σ₀ with _ | σ₀) <;> exact hP
    rw [μ7_of_not scfg _ hP', PMF.pure_map]

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- The hash call after `simify`. -/
theorem netCall_simify (V : View P) (k : P.Row → ZMod 2 → P.KeyCoins) (f4 : P.Flight4)
    (ab : P.OutSeed) (u : Fin P.n → ZMod 2) (c : Core P) (b' : P.Row → ZMod 2)
    (hp : isPost c.phase = true) (nq : NetQ P) :
    netCall (simify scfg V k f4 ab u c b') nq = netCall c nq := by
  obtain ⟨T, pr, vS, n, b₀, k₀, K, ρ, ab₀, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  cases ph <;> simp only [isPost, Bool.false_eq_true] at hp
  all_goals
    cases nq with
    | deliver i =>
      simp only [netCall, simify, lab0]
      split_ifs
      · rcases sOut with _ | m
        · rfl
        · cases m <;> rfl
      · rfl
    | read i => rfl
    | inject i m =>
      simp only [netCall, simify, lab0]
      split_ifs
      · cases m <;> rfl
      · rfl
    | ro _ => rfl

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- The support of the kernel, under the invariant: `simify` of the core, or the core. -/
theorem mem_μ7 (c : Core P) (hc : Inv7 c) {s₁ : Core P} (hs : s₁ ∈ (μ7 scfg c).support) :
    s₁ = c ∨ (isPost c.phase = true ∧ ∃ V k f4 ab u b', s₁ = simify scfg V k f4 ab u c b') := by
  by_cases hP : c.fin = none ∧ isPost c.phase = true
  · obtain ⟨f4, y, b, ab, σ, hd, hb, hab, hσ, hbad, hpass, -⟩ := hc.2 hP.1 hP.2
    have : Nonempty (passSet (vw c f4) c.coins f4) :=
      ⟨⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpass⟩⟩⟩
    rw [μ7_eq scfg c hP.1 hd hb hab hσ hP.2 rfl rfl] at hs
    obtain ⟨b', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    exact Or.inr ⟨hP.2, _, _, _, _, _, _, rfl⟩
  · rw [μ7_of_not scfg c hP, PMF.mem_support_pure_iff] at hs
    exact Or.inl hs

/-! ### The invariant -/

omit [Nonempty P.OutSeed] in
/-- The phase and the coins after flight 3. -/
theorem front3_fin (c : Core P) (h : P.Flight2) (e : Option P.Packet) :
    ∀ r ∈ (front3 c h e).eval.support, r.2.fin = c.fin ∧ r.2.b = c.b ∧ r.2.phase = .wait4 h := by
  intro r hr
  simp only [front3, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind, PMF.support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hr
  obtain ⟨_, _, rfl⟩ := hr
  exact ⟨rfl, rfl, rfl⟩

omit [Nonempty P.Table] in
/-- The mixed decision keeps the invariant. -/
theorem decision_inv7 (c : Core P) {σ : P.Choice} (hσ : c.σ = some σ) (h : P.Flight2)
    (f4 : P.Flight4) (y : BitVec P.wb) :
    ∀ z ∈ (decision scfg ⟨.mixed, true⟩ c h f4 σ y).eval.support, Inv7 z.2 := by
  classical
  intro z hz
  rw [decision_eq] at hz
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hz
  obtain ⟨b, -, ab, -, hz⟩ := hz
  by_cases hbA : badAt (core1 c b ab h f4 y).T (c.sc b ab) (some f4)
  · simp only [backStep, ite_eq_left hbA] at hz
    rw [simDecide_eval] at hz
    split_ifs at hz
    · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      exact ⟨fun hh => by simp [isPre] at hh, fun hh => by simp at hh⟩
    · rw [PMF.mem_support_pure_iff] at hz
      subst hz
      exact ⟨fun hh => by simp [isPre] at hh, fun _ hh => by simp [isPost] at hh⟩
  · simp only [backStep, ite_eq_right hbA, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    rw [honestDecide_eq]
    split_ifs with hacc
    · refine ⟨fun hh => by simp [isPre] at hh, fun _ _ => ⟨f4, y, b, ab, σ, rfl, rfl, rfl, hσ, hbA,
        ?_, fun lab hl => (RPhase.wait6.inj hl).symm⟩⟩
      simp only [simAccept, Bool.and_eq_true] at hacc
      exact hacc.1.2
    · exact ⟨fun hh => by simp [isPre] at hh, fun _ hh => by simp [isPost] at hh⟩

/-- Every leaf of the mixed machine keeps the invariant. -/
theorem leaf_inv7 (r : Route P) (c : Core P) (a : HAns P) (hc : Inv7 c) (hr : r.Fits c) :
    ∀ z ∈ (leaf scfg ⟨.mixed, true⟩ r c a).eval.support, Inv7 z.2 := by
  intro z hz
  cases r with
  | stall via =>
    simp only [leaf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    cases via <;> exact hc
  | ret r =>
    simp only [leaf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    exact hc
  | f1 =>
    simp only [leaf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    have hpre : isPre c.phase = true := by rw [show c.phase = .start from hr]; rfl
    exact ⟨fun _ => hc.1 hpre, fun _ hh => by simp [front1, isPost] at hh⟩
  | f3 via h =>
    obtain ⟨hf, hb, hph⟩ := front3_fin (upd via c) h a.1 z hz
    have hpre : isPre c.phase = true := by rw [show c.phase = .wait2 from hr]; rfl
    obtain ⟨hb₀, hf₀⟩ := hc.1 hpre
    refine ⟨fun _ => ⟨?_, ?_⟩, fun _ hh => by rw [hph] at hh; simp [isPost] at hh⟩
    · rw [hb]; cases via <;> exact hb₀
    · rw [hf]; cases via <;> exact hf₀
  | dec via h f4 σ =>
    exact decision_inv7 scfg (upd via c) (by cases via <;> exact hr.2) h f4 a.2 z hz
  | f6 via lab σ f6 =>
    simp only [leaf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hz
    subst hz
    obtain ⟨hph, -⟩ := hr
    rcases hfin : c.fin with _ | fn
    · obtain ⟨f4, y, b, ab, σ', hd, hb, hab, hσ, hbad, hpass, -⟩ :=
        hc.2 hfin (by rw [hph]; rfl)
      obtain ⟨o, ho⟩ := flight6_fields (upd via c) (by cases via <;> exact hfin)
        (by cases via <;> exact hb) (by cases via <;> exact hab) lab σ f6
      rw [ho]
      refine ⟨fun hh => by simp [isPre] at hh, fun _ _ => ⟨f4, y, b, ab, σ', ?_, ?_, ?_, ?_, ?_,
        ?_, fun lab' hl => by cases hl⟩⟩
      all_goals cases via
      all_goals first | exact hd | exact hb | exact hab | exact hσ | exact hbad | exact hpass
    · have hu : (upd via c).fin = some fn := by cases via <;> exact hfin
      refine ⟨fun hh => ?_, fun hh => ?_⟩
      · simp [flight6Core, hu, isPre] at hh
      · simp [flight6Core, hu] at hh

/-- Every classical activation of the mixed machine keeps the invariant. -/
theorem net_inv7 (c : Core P) (hc : Inv7 c) (nq : NetQ P) (a : HAns P) :
    ∀ z ∈ (netStepC scfg ⟨.mixed, true⟩ c nq a).eval.support, Inv7 z.2 := by
  rw [netStepC_eq_leaf]
  exact leaf_inv7 scfg _ c a hc (route_fits c nq)

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
/-- The party input keeps the invariant. -/
theorem input_inv7 (c : Core P) (hc : Inv7 c) (x : BatchInput P) : Inv7 (inputCore x c).2 := by
  obtain ⟨T, pr, vS, n, b₀, k₀, K, ρ, ab₀, σ₀, ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  cases x with
  | choose σ =>
    rcases σ₀ with _ | σ₀
    · refine ⟨hc.1, fun hf hp => ?_⟩
      obtain ⟨_, _, _, _, _, -, -, -, hσ, -⟩ := hc.2 hf hp
      cases hσ
    · exact hc
  | query => exact hc
  | send _ => exact hc

/-! ### Step 7 -/

include hrows hsolve in
/-- **Step 7, the `step` hypothesis**: at every activation from a core with the invariant, the
simulator's handler after the kernel is the mixed handler followed by the kernel, over every
stateful oracle. -/
theorem step7_kernel (q : RIdx P) (c : Core P) (hc : Inv7 c) :
    KStepH (fun s => (coreHandle scfg ⟨.sim, true⟩ q).run s)
      (fun s => (coreHandle scfg ⟨.mixed, true⟩ q).run s) (μ7 scfg) c :=
  coreHandle_kstep scfg _ _ (μ7 scfg) c
    (fun s₁ hs₁ => by
      rcases mem_μ7 scfg c hc hs₁ with rfl | ⟨-, _, _, _, _, _, _, rfl⟩
      · rfl
      · rfl)
    (fun s₁ hs₁ nq => by
      rcases mem_μ7 scfg c hc hs₁ with rfl | ⟨hp, _, _, _, _, _, _, rfl⟩
      · rfl
      · exact netCall_simify scfg _ _ _ _ _ c _ hp nq)
    (input_kernel7 scfg c hc) (net_kernel7 scfg hrows hsolve c hc) q

/-- **Step 7, the `keep` hypothesis**: the mixed handler keeps the invariant. -/
theorem step7_keep (q : RIdx P) (c : Core P) (hc : Inv7 c) :
    KKeepH (fun s => (coreHandle scfg ⟨.mixed, true⟩ q).run s) Inv7 c :=
  coreHandle_kkeep scfg _ Inv7 c hc (input_inv7 c hc) (net_inv7 scfg c hc) q

include hrows hsolve in
/-- The `step` hypothesis on the flat machines (with `hashTable`). -/
theorem step7_flat_kernel (q : RIdx P) (s : Core P × P.BindTable) (hc : Inv7 s.1) :
    KStepH (fun s => (flatCore P scfg ⟨.sim, true⟩ q).run s)
      (fun s => (flatCore P scfg ⟨.mixed, true⟩ q).run s) (flatK (μ7 scfg)) s :=
  flatCore_kstep scfg _ _ (μ7 scfg) s
    (fun s₁ hs₁ => by
      rcases mem_μ7 scfg s.1 hc hs₁ with rfl | ⟨-, _, _, _, _, _, _, rfl⟩
      · rfl
      · rfl)
    (fun s₁ hs₁ nq => by
      rcases mem_μ7 scfg s.1 hc hs₁ with rfl | ⟨hp, _, _, _, _, _, _, rfl⟩
      · rfl
      · exact netCall_simify scfg _ _ _ _ _ s.1 _ hp nq)
    (input_kernel7 scfg s.1 hc) (net_kernel7 scfg hrows hsolve s.1 hc) q

/-- The `keep` hypothesis on the flat machine. -/
theorem step7_flat_keep (q : RIdx P) (s : Core P × P.BindTable) (hc : Inv7 s.1) :
    KKeepH (fun s => (flatCore P scfg ⟨.mixed, true⟩ q).run s) (fun s => Inv7 s.1) s :=
  flatCore_kkeep scfg _ Inv7 s hc (input_inv7 s.1 hc) (net_inv7 scfg s.1 hc) q

end Step

end Kernel


/-! ### The initial law and the `hashTable` check -/

section Flat7

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins)
  (scfg : SimConfig P)

/-- Hybrids 6 and 7 start alike (the back end is not read at `init`). -/
theorem initCore_h7 : initCore P keyS HybCfg.h7 = initCore P keyS HybCfg.h6 := rfl

/-- The initial cores of hybrid 6 are at `start` and satisfy the invariant. -/
theorem initCore_inv7 :
    ∀ c ∈ (initCore P keyS HybCfg.h6).eval.support, Inv7 c ∧ c.phase = .start := by
  intro c hc
  rw [initCore, ProbComp.eval_map] at hc
  obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
  exact ⟨⟨fun _ => ⟨rfl, rfl⟩, fun _ hh => by simp [coreOf, isPost] at hh⟩, rfl⟩

/-- **Step 7, the `init` hypothesis**: the initial law of hybrid 7 is that of hybrid 6 followed
by the kernel (which is the identity there). -/
theorem step7_init :
    (initCore P keyS HybCfg.h7).eval = (initCore P keyS HybCfg.h6).eval.bind (μ7 scfg) := by
  rw [initCore_h7]
  symm
  rw [Cslib.Probability.PMF.bind_congr_on_support _ _ PMF.pure fun c hc =>
    μ7_of_not scfg c fun hh => by
      rw [(initCore_inv7 keyS c hc).2] at hh
      simp [isPost] at hh]
  exact PMF.bind_pure _

/-- **The `hashTable` check of step 7**: `run_eq_of_kernel` applied to the flat machines of
hybrids 7 (`sim`) and 6 (`mixed`). -/
theorem step7_flat_run (hrows : ∀ i, i ∈ scfg.rows) (hsolve : scfg.solve.Correct) {WZ : Type}
    [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (SFlat P keyS scfg ⟨.sim, true⟩ HybCfg.h7).run Z ρ =
      (SFlat P keyS scfg ⟨.mixed, true⟩ HybCfg.h6).run Z ρ := by
  refine QMachine.run_eq_of_kernel (SFlat P keyS scfg ⟨.sim, true⟩ HybCfg.h7)
    (SFlat P keyS scfg ⟨.mixed, true⟩ HybCfg.h6) (fun s => Inv7 s.1) (flatK (μ7 scfg)) ?_ ?_
    (flat_init keyS scfg _ _ _ _ (μ7 scfg) (step7_init keyS scfg)) ?_ Z ρ
  · intro q s hs τ oracle t
    exact step7_flat_kernel scfg hrows hsolve q s hs τ oracle t
  · intro q s hs τ oracle t r s' t' h
    exact step7_flat_keep scfg q s hs τ oracle t r s' t' h
  · intro s hs
    exact (initCore_inv7 keyS _ (flat_init_support keyS scfg _ HybCfg.h6 s hs)).1

/-- The same check for `SFix … .comp (hashTable P)`. -/
theorem step7_comp_run (hrows : ∀ i, i ∈ scfg.rows) (hsolve : scfg.solve.Correct) {WZ : Type}
    [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((SFix P keyS scfg ⟨.sim, true⟩ HybCfg.h7).comp (hashTable P)).run Z ρ =
      ((SFix P keyS scfg ⟨.mixed, true⟩ HybCfg.h6).comp (hashTable P)).run Z ρ := by
  rw [SFix_comp_eq, SFix_comp_eq]
  exact step7_flat_run keyS scfg hrows hsolve Z ρ

end Flat7

end QromOT.BatchOTq.Sender.Back
