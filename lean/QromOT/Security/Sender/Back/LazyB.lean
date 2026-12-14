import QromOT.Security.Sender.Back.Lazy

/-!
# Step 6a: the lazy coins `b`, `ab`

The kernel `μB` fills the empty coin slots with uniform coins (`fillB`). With the invariant
`InvB` (the opposite keys are honest, `K = none`; at `wait6 lab` both coins are set) it
intertwines the handlers (`bLazy_step`, `bLazy_keep`) and, for `opp = honest`, the initial laws
(`bLazy_init`). The coins are read only at the decision (`drawOpt`), at flight 6 (after the
decision), and by `keysOf` under `K = some` (`front1_setB`); no other read exists.

`step6a`: hybrid 5 and hybrid 5 with lazy `v`, `b`, `ab` (`h5L`) run alike with the packet hash.
-/

namespace QromOT.BatchOTq.Sender.Back

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Sender QromOT.BatchOT.CorruptSender
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

/-! ### Resampling, in general -/

/-- A draw `x` in the middle of a law, resampled: the law does not change. -/
theorem resample_inv {α β γ δ : Type} (A : PMF α) (U : PMF β) (R : PMF γ) (mk : α → β → γ → δ)
    (set : δ → β → δ) (hset : ∀ a x r z, set (mk a x r) z = mk a z r) :
    (A.bind fun a => U.bind fun x => R.bind fun r => PMF.pure (mk a x r)).bind
        (fun d => U.map (set d)) =
      A.bind fun a => U.bind fun x => R.bind fun r => PMF.pure (mk a x r) := by
  simp only [PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun a => ?_)
  have h1 : ∀ x r, U.map (set (mk a x r)) = U.bind fun z => PMF.pure (mk a z r) := fun x r => by
    show U.bind (PMF.pure ∘ set (mk a x r)) = _
    refine congrArg _ (funext fun z => ?_)
    rw [Function.comp_apply, hset]
  simp only [h1]
  rw [PMF.bind_const, PMF.bind_comm R U]

section Draws

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins)

variable (P) in
/-- The draws before the raw choice. -/
noncomputable def headB : PMF (P.Table × P.Table × FirstNonce P) :=
  (𝒰 P.Table).bind fun T₀ => (𝒰 P.Table).bind fun v => (𝒰 (FirstNonce P)).bind fun n =>
    PMF.pure (T₀, v, n)

variable (P) in
/-- The draws after the raw choice. -/
noncomputable def tailB :
    PMF ((P.Row × ZMod 2 → P.KeyCoins) × (P.Row → P.Key) × P.Seed × P.OutSeed) :=
  (samplePi (ι := P.Row × ZMod 2) keyS).eval.bind fun k => (𝒰 (P.Row → P.Key)).bind fun K =>
    (𝒰 P.Seed).bind fun ρ => (𝒰 P.OutSeed).bind fun ab => PMF.pure (k, K, ρ, ab)

theorem drawAll_eval_b :
    (drawAll P keyS).eval = (headB P).bind fun a => (𝒰 (P.Row → ZMod 2)).bind fun b =>
      (tailB P keyS).bind fun r =>
        PMF.pure (⟨a.1, a.2.1, a.2.2, b, r.1, r.2.1, r.2.2.1, r.2.2.2⟩ : Draws P) := by
  simp only [drawAll, headB, tailB, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]

variable (P) in
/-- The draws before the output-map seed. -/
noncomputable def headAB :
    PMF (P.Table × P.Table × FirstNonce P × (P.Row → ZMod 2) × (P.Row × ZMod 2 → P.KeyCoins) ×
      (P.Row → P.Key) × P.Seed) :=
  (𝒰 P.Table).bind fun T₀ => (𝒰 P.Table).bind fun v => (𝒰 (FirstNonce P)).bind fun n =>
    (𝒰 (P.Row → ZMod 2)).bind fun b => (samplePi (ι := P.Row × ZMod 2) keyS).eval.bind fun k =>
      (𝒰 (P.Row → P.Key)).bind fun K => (𝒰 P.Seed).bind fun ρ => PMF.pure (T₀, v, n, b, k, K, ρ)

theorem drawAll_eval_ab :
    (drawAll P keyS).eval = (headAB P keyS).bind fun a => (𝒰 P.OutSeed).bind fun ab =>
      (PMF.pure ()).bind fun _ =>
        PMF.pure (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2, ab⟩ :
          Draws P) := by
  simp only [drawAll, headAB, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]

theorem drawAll_inv_b :
    (drawAll P keyS).eval.bind (fun d => (𝒰 (P.Row → ZMod 2)).map fun z => { d with b := z }) =
      (drawAll P keyS).eval := by
  rw [drawAll_eval_b]
  exact resample_inv (headB P) (𝒰 (P.Row → ZMod 2)) (tailB P keyS)
    (fun a b r => (⟨a.1, a.2.1, a.2.2, b, r.1, r.2.1, r.2.2.1, r.2.2.2⟩ : Draws P))
    (fun d z => { d with b := z }) fun _ _ _ _ => rfl

theorem drawAll_inv_ab :
    (drawAll P keyS).eval.bind (fun d => (𝒰 P.OutSeed).map fun z => { d with ab := z }) =
      (drawAll P keyS).eval := by
  rw [drawAll_eval_ab]
  exact resample_inv (headAB P keyS) (𝒰 P.OutSeed) (PMF.pure ())
    (fun a ab _ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2, ab⟩
        :
      Draws P))
    (fun d z => { d with ab := z }) fun _ _ _ _ => rfl

/-- **The coins of `drawAll` resampled**: a function of the draws that reads `b` and `ab` only
through its last two arguments may take fresh uniform coins instead. -/
theorem drawAll_resampleB {β : Type} (Ψ : Draws P → (P.Row → ZMod 2) → P.OutSeed → β)
    (hΨ : ∀ d w w' z z', Ψ { d with b := w, ab := w' } z z' = Ψ d z z') :
    (drawAll P keyS).eval.map (fun d => Ψ d d.b d.ab) =
      (drawAll P keyS).eval.bind fun d =>
        (𝒰 (P.Row → ZMod 2)).bind fun z => (𝒰 P.OutSeed).map (Ψ d z) := by
  set G : Draws P → β := fun d => Ψ d d.b d.ab
  have hA : ∀ d, ((𝒰 (P.Row → ZMod 2)).bind fun z => (𝒰 P.OutSeed).map (Ψ d z)) =
      (((𝒰 (P.Row → ZMod 2)).map fun z => { d with b := z }).bind
        fun d' => (𝒰 P.OutSeed).map fun z' => { d' with ab := z' }).map G := by
    intro d
    rw [PMF.map_bind, PMF.bind_map]
    refine congrArg _ (funext fun z => ?_)
    rw [Function.comp_apply, PMF.map_comp]
    refine congrArg (fun f => PMF.map f (𝒰 P.OutSeed)) (funext fun z' => ?_)
    exact (hΨ d z z' z z').symm
  symm
  simp only [hA]
  rw [← PMF.map_bind, ← PMF.bind_bind, drawAll_inv_b, drawAll_inv_ab]

end Draws

/-! ### The kernel of the coins -/

/-- The core with its empty coin slots filled with `b`, `ab`. -/
def fillB (c : Core P) (b : P.Row → ZMod 2) (ab : P.OutSeed) : Core P :=
  setB c (some (c.b.getD b)) (some (c.ab.getD ab))

/-- The invariant of step 6a for the coins: honest opposite keys, and both coins set at
`wait6`. -/
def InvB (c : Core P) : Prop :=
  c.K = none ∧ ∀ lab, c.phase = .wait6 lab → c.b.isSome ∧ c.ab.isSome

theorem upd_K (via : Option (Flight P)) (c : Core P) : (upd via c).K = c.K := by cases via <;> rfl
theorem upd_b (via : Option (Flight P)) (c : Core P) : (upd via c).b = c.b := by cases via <;> rfl
theorem upd_ab (via : Option (Flight P)) (c : Core P) : (upd via c).ab = c.ab := by
  cases via <;> rfl
theorem upd_phase (via : Option (Flight P)) (c : Core P) : (upd via c).phase = c.phase := by
  cases via <;> rfl

theorem inputCore_setB (x : BatchInput P) (c : Core P) (ob : Option (P.Row → ZMod 2))
    (oab : Option P.OutSeed) :
    inputCore x (setB c ob oab) = ((inputCore x c).1, setB (inputCore x c).2 ob oab) := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  cases x <;> (rcases σ' with _ | σ) <;> rfl

theorem inputCore_fields (x : BatchInput P) (c : Core P) :
    (inputCore x c).2.K = c.K ∧ (inputCore x c).2.b = c.b ∧ (inputCore x c).2.ab = c.ab ∧
      (inputCore x c).2.phase = c.phase := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  cases x <;> (rcases σ' with _ | σ) <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem flight6Core_fields (c : Core P) (lab : P.Row → P.L) (σ : P.Choice) (f6 : P.Flight6) :
    (flight6Core c lab σ f6).2.K = c.K ∧ (flight6Core c lab σ f6).2.b = c.b ∧
      (flight6Core c lab σ f6).2.ab = c.ab := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  unfold flight6Core
  rcases fin with _ | fin
  · rcases b with _ | b <;> rcases ab with _ | ab
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · dsimp only
      rcases Receiver.output T (Core.sc _ b ab).recv σ (some lab) (some f6) with _ | o <;>
        exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem honestDecide_K (c₁ : Core P) (rc : RecvCoins P) (cons : Bool) (h : P.Flight2)
    (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    (honestDecide c₁ rc cons h f4 σ y).2.K = c₁.K := by
  unfold honestDecide
  rcases honestState c₁.T rc cons c₁.eS (some h) (some f4) y with _ | lab
  · rfl
  · dsimp only
    rcases Receiver.flight5 rc σ (some lab) with _ | f5 <;> rfl

section Coins

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem simDecide_K (c₁ : Core P) (s : SimCoins P) (cons : Bool) (h : P.Flight2) (f4 : P.Flight4)
    (y : BitVec P.wb) : ∀ r ∈ (simDecide scfg c₁ s cons h f4 y).eval.support, r.2.K = c₁.K := by
  intro r hr
  unfold simDecide at hr
  split_ifs at hr
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind, PMF.support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff] at hr
    obtain ⟨_, _, rfl⟩ := hr
    rfl
  · simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    rfl

omit [Nonempty P.Table] [Nonempty P.OutSeed] in
theorem backStep_fields (kn : Knobs) (c₁ : Core P) (s : SimCoins P) (h : P.Flight2)
    (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    ∀ r ∈ (backStep scfg kn c₁ s h f4 σ y).eval.support,
      r.2.K = c₁.K ∧ r.2.b = c₁.b ∧ r.2.ab = c₁.ab := by
  intro r hr
  have hB := backStep_setB scfg kn c₁ c₁.b c₁.ab s h f4 σ y
  rw [setB_self] at hB
  have hbab : r.2.b = c₁.b ∧ r.2.ab = c₁.ab := by
    rw [hB] at hr
    obtain ⟨r', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact ⟨rfl, rfl⟩
  refine ⟨?_, hbab⟩
  rcases kn with ⟨bk, cons⟩
  cases bk
  · simp only [backStep, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact honestDecide_K _ _ _ _ _ _ _
  · by_cases hb : badAt c₁.T s (some f4)
    · simp only [backStep, hb, ite_true] at hr
      exact simDecide_K scfg _ _ _ _ _ _ r hr
    · simp only [backStep, hb, ite_false, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff] at hr
      subst hr
      exact honestDecide_K _ _ _ _ _ _ _
  · exact simDecide_K scfg _ _ _ _ _ _ r hr

omit [Nonempty P.Table] in
theorem decision_fields (kn : Knobs) (c : Core P) (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice)
    (y : BitVec P.wb) : ∀ r ∈ (decision scfg kn c h f4 σ y).eval.support,
      r.2.K = c.K ∧ r.2.b.isSome ∧ r.2.ab.isSome := by
  intro r hr
  rw [decision_eq] at hr
  simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨b, -, ab, -, hr⟩ := hr
  obtain ⟨hK, hb, hab⟩ := backStep_fields scfg kn _ _ h f4 σ y r hr
  refine ⟨hK, ?_, ?_⟩
  · rw [hb]
    rfl
  · rw [hab]
    rfl

omit [Nonempty P.OutSeed] in
theorem front3_fields (c : Core P) (h : P.Flight2) (e : Option P.Packet) :
    ∀ r ∈ (front3 c h e).eval.support,
      r.2.K = c.K ∧ r.2.b = c.b ∧ r.2.ab = c.ab ∧ r.2.phase = .wait4 h := by
  intro r hr
  simp only [front3, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind, PMF.support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hr
  obtain ⟨_, _, rfl⟩ := hr
  exact ⟨rfl, rfl, rfl, rfl⟩

omit [Nonempty P.OutSeed] in
theorem front3_setB (c : Core P) (ob : Option (P.Row → ZMod 2)) (oab : Option P.OutSeed)
    (h : P.Flight2) (e : Option P.Packet) :
    (front3 (setB c ob oab) h e).eval =
      (front3 c h e).eval.map (fun r => (r.1, setB r.2 ob oab)) := by
  simp only [front3, setB_vS, setB_T, setB_ρ, setB_coins, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  rfl

/-- **The kernel of step 6a for the coins**: the empty coin slots filled with uniform coins. -/
noncomputable def μB (c : Core P) : PMF (Core P) :=
  (𝒰 (P.Row → ZMod 2)).bind fun b => (𝒰 P.OutSeed).map fun ab => fillB c b ab

omit [Nonempty P.Table] in
theorem mem_μB {c s₁ : Core P} (h : s₁ ∈ (μB c).support) : ∃ b ab, s₁ = fillB c b ab := by
  rw [μB, PMF.mem_support_bind_iff] at h
  obtain ⟨b, -, hb⟩ := h
  obtain ⟨ab, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
  exact ⟨b, ab, rfl⟩

omit [Nonempty P.Table] in
theorem μB_of_some (c : Core P) (hb : c.b.isSome) (hab : c.ab.isSome) : μB c = PMF.pure c := by
  obtain ⟨b₀, hb₀⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨ab₀, hab₀⟩ := Option.isSome_iff_exists.mp hab
  have hfill : ∀ b ab, fillB c b ab = c := fun b ab => by
    show setB c (some (c.b.getD b)) (some (c.ab.getD ab)) = c
    rw [hb₀, hab₀, Option.getD_some, Option.getD_some, ← hb₀, ← hab₀]
    rfl
  simp only [μB, hfill]
  rw [show (fun _ : P.OutSeed => c) = Function.const P.OutSeed c from rfl, PMF.map_const,
    PMF.bind_const]

omit [Nonempty P.Table] in
/-- A law whose outcomes all have both coins set, at a core with both coins set. -/
theorem set_kernel {ρ : Type} (G : PMF (ρ × Core P)) (c : Core P) (hc : μB c = PMF.pure c)
    (hG : ∀ y ∈ G.support, y.2.b.isSome ∧ y.2.ab.isSome) :
    (μB c).bind (fun _ => G) = G.bind fun y => (μB y.2).map fun s₁ => (y.1, s₁) := by
  rw [hc, PMF.pure_bind]
  conv_lhs => rw [← PMF.bind_pure G]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
  rw [μB_of_some _ (hG y hy).1 (hG y hy).2, PMF.pure_map]

omit [Nonempty P.Table] in
/-- A law that commutes with every change of the coin slots intertwines with `μB`. -/
theorem bFrame_kernel {ρ : Type} (G : Core P → PMF (ρ × Core P)) (c : Core P)
    (hG : ∀ ob oab, G (setB c ob oab) = (G c).map fun r => (r.1, setB r.2 ob oab)) :
    (μB c).bind G = (G c).bind fun y => (μB y.2).map fun s₁ => (y.1, s₁) := by
  have hsupp : ∀ y ∈ (G c).support, y.2.b = c.b ∧ y.2.ab = c.ab := by
    intro y hy
    have h0 := hG c.b c.ab
    rw [setB_self] at h0
    rw [h0] at hy
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact ⟨rfl, rfl⟩
  calc (μB c).bind G
      = (𝒰 (P.Row → ZMod 2)).bind fun b => (𝒰 P.OutSeed).bind fun ab => (G c).bind fun r =>
          PMF.pure (r.1, setB r.2 (some (c.b.getD b)) (some (c.ab.getD ab))) := by
        rw [μB, PMF.bind_bind]
        refine congrArg _ (funext fun b => ?_)
        rw [PMF.bind_map]
        refine congrArg _ (funext fun ab => ?_)
        rw [Function.comp_apply, fillB, hG]
        rfl
    _ = (G c).bind fun r => (𝒰 (P.Row → ZMod 2)).bind fun b => (𝒰 P.OutSeed).bind fun ab =>
          PMF.pure (r.1, setB r.2 (some (c.b.getD b)) (some (c.ab.getD ab))) := by
        refine (congrArg _ (funext fun b => PMF.bind_comm _ _ _)).trans ?_
        exact PMF.bind_comm _ _ _
    _ = _ := by
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
        rw [μB, PMF.map_bind]
        refine congrArg _ (funext fun b => ?_)
        rw [PMF.map_comp]
        show _ = (𝒰 P.OutSeed).bind fun ab =>
          PMF.pure (y.1, setB y.2 (some (y.2.b.getD b)) (some (y.2.ab.getD ab)))
        rw [(hsupp y hy).1, (hsupp y hy).2]

omit [Nonempty P.Table] in
theorem μB_upd (via : Option (Flight P)) (c : Core P) : (μB c).map (upd via) = μB (upd via c) := by
  rw [μB, μB, PMF.map_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ab => ?_)
  show upd via (setB c _ _) = setB (upd via c) _ _
  rw [upd_setB, upd_b, upd_ab]

theorem drawOpt_eval {α : Type} [Fintype α] [Nonempty α] (o : Option α) :
    (drawOpt o).eval = (𝒰 α).map o.getD := by
  cases o with
  | none =>
    rw [drawOpt, ProbComp.eval_uniform]
    exact (PMF.map_id _).symm
  | some a =>
    rw [drawOpt, ProbComp.eval_pure]
    exact (PMF.map_const _ _).symm

omit [Nonempty P.Table] in
/-- **The decision at the kernel of the coins**: the coins drawn at `init` (and read by
`drawOpt (some _)`) or at the decision give the same step. No invariant is needed. -/
theorem decision_bkernel (kn : Knobs) (c : Core P) (h : P.Flight2) (f4 : P.Flight4)
    (σ : P.Choice) (y : BitVec P.wb) :
    (μB c).bind (fun s₁ => (decision scfg kn s₁ h f4 σ y).eval) =
      (decision scfg kn c h f4 σ y).eval.bind fun r => (μB r.2).map fun s₁ => (r.1, s₁) := by
  set X : (P.Row → ZMod 2) → P.OutSeed → PMF (NetR P × Core P) := fun b ab =>
    (backStep scfg kn (core1 c b ab h f4 y) (c.sc b ab) h f4 σ y).eval
  have hdec : (decision scfg kn c h f4 σ y).eval =
      (𝒰 (P.Row → ZMod 2)).bind fun b => (𝒰 P.OutSeed).bind fun ab => X (c.b.getD b) (c.ab.getD ab)
          := by
    rw [decision_eq, ProbComp.eval_bind, drawOpt_eval, PMF.bind_map]
    refine congrArg _ (funext fun b => ?_)
    rw [Function.comp_apply, ProbComp.eval_bind, drawOpt_eval, PMF.bind_map]
    rfl
  have hfill : ∀ b ab, (decision scfg kn (fillB c b ab) h f4 σ y).eval =
      X (c.b.getD b) (c.ab.getD ab) := fun b ab => by
    rw [decision_eq]
    simp only [ProbComp.eval_bind, fillB, setB_b, setB_ab, drawOpt, ProbComp.eval_pure,
      PMF.pure_bind]
    rfl
  have hX : ∀ b ab, (X b ab).bind (fun r => (μB r.2).map fun s₁ => (r.1, s₁)) = X b ab :=
    fun b ab => by
      conv_rhs => rw [← PMF.bind_pure (X b ab)]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      obtain ⟨-, hb, hab⟩ := backStep_fields scfg kn _ _ h f4 σ y r hr
      rw [μB_of_some _ (by rw [hb]; rfl) (by rw [hab]; rfl), PMF.pure_map]
  rw [hdec]
  simp only [PMF.bind_bind, hX]
  rw [μB, PMF.bind_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [PMF.bind_map]
  refine congrArg _ (funext fun ab => ?_)
  rw [Function.comp_apply, hfill]

/-- Every leaf at the kernel of the coins, under the invariant, on a fitting route. -/
theorem leaf_bkernel (kn : Knobs) (r : Route P) (c : Core P) (a : HAns P) (hc : InvB c)
    (hr : r.Fits c) :
    (μB c).bind (fun s₁ => (leaf scfg kn r s₁ a).eval) =
      (leaf scfg kn r c a).eval.bind fun y => (μB y.2).map fun s₁ => (y.1, s₁) := by
  cases r with
  | stall via =>
    exact bFrame_kernel _ c fun ob oab => by
      simp only [leaf, ProbComp.eval_pure, PMF.pure_map, upd_setB]
  | ret r =>
    exact bFrame_kernel _ c fun ob oab => by simp only [leaf, ProbComp.eval_pure, PMF.pure_map]
  | f1 =>
    exact bFrame_kernel _ c fun ob oab => by
      simp only [leaf, ProbComp.eval_pure, PMF.pure_map, front1_setB _ _ _ hc.1]
  | f3 via h =>
    exact bFrame_kernel _ c fun ob oab => by simp only [leaf, upd_setB, front3_setB]
  | dec via h f4 σ =>
    show (μB c).bind (fun s₁ => (decision scfg kn (upd via s₁) h f4 σ a.2).eval) =
      (decision scfg kn (upd via c) h f4 σ a.2).eval.bind _
    rw [← decision_bkernel, ← μB_upd, PMF.bind_map]
    rfl
  | f6 via lab σ f6 =>
    obtain ⟨hb, hab⟩ := hc.2 lab hr.1
    have hc' : μB c = PMF.pure c := μB_of_some c hb hab
    have := set_kernel (leaf scfg kn (.f6 via lab σ f6) c a).eval c hc' fun y hy => by
      simp only [leaf, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hy
      subst hy
      obtain ⟨-, h1, h2⟩ := flight6Core_fields (upd via c) lab σ f6
      rw [h1, h2, upd_b, upd_ab]
      exact ⟨hb, hab⟩
    rw [← this, hc', PMF.pure_bind, PMF.pure_bind]

/-- Every classical activation at the kernel of the coins, under the invariant. -/
theorem netStepC_bkernel (kn : Knobs) (c : Core P) (hc : InvB c) (nq : NetQ P) (a : HAns P) :
    (μB c).bind (fun s₁ => (netStepC scfg kn s₁ nq a).eval) =
      (netStepC scfg kn c nq a).eval.bind fun y => (μB y.2).map fun s₁ => (y.1, s₁) := by
  rw [Cslib.Probability.PMF.bind_congr_on_support _ _
      (fun s₁ => (leaf scfg kn (route c nq) s₁ a).eval) fun s₁ hs₁ => by
        obtain ⟨b, ab, rfl⟩ := mem_μB hs₁
        rw [netStepC_eq_leaf]
        rfl,
    netStepC_eq_leaf]
  exact leaf_bkernel scfg kn _ c a hc (route_fits c nq)

/-- The invariant is kept by every leaf on a fitting route. -/
theorem leaf_invB (kn : Knobs) (r : Route P) (c : Core P) (a : HAns P) (hc : InvB c)
    (hr : r.Fits c) : ∀ y ∈ (leaf scfg kn r c a).eval.support, InvB y.2 := by
  intro y hy
  cases r with
  | stall via =>
    simp only [leaf, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨(upd_K via c).trans hc.1, fun lab hl => ?_⟩
    rw [upd_phase] at hl
    rw [upd_b, upd_ab]
    exact hc.2 lab hl
  | ret r =>
    simp only [leaf, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact hc
  | f1 =>
    simp only [leaf, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨hc.1, fun lab hl => by cases hl⟩
  | f3 via h =>
    obtain ⟨hK, -, -, hph⟩ := front3_fields (upd via c) h a.1 y hy
    refine ⟨hK.trans ((upd_K via c).trans hc.1), fun lab hl => ?_⟩
    rw [hph] at hl
    cases hl
  | dec via h f4 σ =>
    obtain ⟨hK, hb, hab⟩ := decision_fields scfg kn (upd via c) h f4 σ a.2 y hy
    exact ⟨hK.trans ((upd_K via c).trans hc.1), fun _ _ => ⟨hb, hab⟩⟩
  | f6 via lab σ f6 =>
    simp only [leaf, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    obtain ⟨hK, hb, hab⟩ := flight6Core_fields (upd via c) lab σ f6
    obtain ⟨hb', hab'⟩ := hc.2 lab hr.1
    refine ⟨hK.trans ((upd_K via c).trans hc.1), fun _ _ => ?_⟩
    rw [hb, hab, upd_b, upd_ab]
    exact ⟨hb', hab'⟩

/-- **Step 6a for the coins, the handlers**: the `step` hypothesis of `run_eq_of_kernel` at every
port and every core of the invariant, against every stateful oracle, with the kernel `μB`. -/
theorem bLazy_step (kn : Knobs) (q : RIdx P) (c : Core P) (hc : InvB c) :
    KStepH (fun s => (coreHandle scfg kn q).run s) (fun s => (coreHandle scfg kn q).run s) μB c :=
  coreHandle_kstep scfg kn kn μB c
    (fun s₁ hs₁ => by
      obtain ⟨b, ab, rfl⟩ := mem_μB hs₁
      rfl)
    (fun s₁ hs₁ nq => by
      obtain ⟨b, ab, rfl⟩ := mem_μB hs₁
      rfl)
    (fun x => bFrame_kernel (fun s₁ => PMF.pure (inputCore x s₁)) c fun ob oab => by
      simp only [inputCore_setB, PMF.pure_map])
    (fun nq a => netStepC_bkernel scfg kn c hc nq a) q

/-- **Step 6a for the coins, the invariant**: the `keep` hypothesis of `run_eq_of_kernel`. -/
theorem bLazy_keep (kn : Knobs) (q : RIdx P) (c : Core P) (hc : InvB c) :
    KKeepH (fun s => (coreHandle scfg kn q).run s) InvB c :=
  coreHandle_kkeep scfg kn InvB c hc
    (fun x => by
      obtain ⟨hK, hb, hab, hph⟩ := inputCore_fields x c
      refine ⟨hK.trans hc.1, fun lab hl => ?_⟩
      rw [hph] at hl
      rw [hb, hab]
      exact hc.2 lab hl)
    (fun nq a y hy => by
      rw [netStepC_eq_leaf] at hy
      exact leaf_invB scfg kn _ c a hc (route_fits c nq) y hy) q

theorem bLazy_flat_step (kn : Knobs) (q : RIdx P) (s : Core P × P.BindTable) (hc : InvB s.1) :
    KStepH (fun s => (flatCore P scfg kn q).run s) (fun s => (flatCore P scfg kn q).run s)
      (flatK μB) s :=
  flatCore_kstep scfg kn kn μB s
    (fun s₁ hs₁ => by
      obtain ⟨b, ab, rfl⟩ := mem_μB hs₁
      rfl)
    (fun s₁ hs₁ nq => by
      obtain ⟨b, ab, rfl⟩ := mem_μB hs₁
      rfl)
    (fun x => bFrame_kernel (fun s₁ => PMF.pure (inputCore x s₁)) s.1 fun ob oab => by
      simp only [inputCore_setB, PMF.pure_map])
    (fun nq a => netStepC_bkernel scfg kn s.1 hc nq a) q

theorem bLazy_flat_keep (kn : Knobs) (q : RIdx P) (s : Core P × P.BindTable) (hc : InvB s.1) :
    KKeepH (fun s => (flatCore P scfg kn q).run s) (fun s => InvB s.1) s :=
  flatCore_kkeep scfg kn InvB s hc
    (fun x => by
      obtain ⟨hK, hb, hab, hph⟩ := inputCore_fields x s.1
      refine ⟨hK.trans hc.1, fun lab hl => ?_⟩
      rw [hph] at hl
      rw [hb, hab]
      exact hc.2 lab hl)
    (fun nq a y hy => by
      rw [netStepC_eq_leaf] at hy
      exact leaf_invB scfg kn _ s.1 a hc (route_fits s.1 nq) y hy) q

end Coins

section BInit

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins)

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
/-- With honest opposite keys, the eager core is the lazy core with the drawn coins filled in
(`keysOf` does not read `b` under `K = none`). -/
theorem coreOf_bEager (cfg : HybCfg) (hopp : cfg.opp = .honest) (d : Draws P) :
    coreOf { cfg with bLazy := false } d = fillB (coreOf { cfg with bLazy := true } d) d.b d.ab :=
        by
  obtain ⟨prog, refresh, opp, vL, bL, back, cons⟩ := cfg
  cases hopp
  cases prog <;> rfl

/-- **Step 6a for the coins, the initial laws**, for every configuration with honest opposite
keys. -/
theorem bLazy_init (cfg : HybCfg) (hopp : cfg.opp = .honest) :
    (initCore P keyS { cfg with bLazy := false }).eval =
      (initCore P keyS { cfg with bLazy := true }).eval.bind μB := by
  simp only [initCore, ProbComp.eval_map, PMF.bind_map]
  rw [funext (coreOf_bEager cfg hopp)]
  exact drawAll_resampleB keyS (fun d z z' => fillB (coreOf { cfg with bLazy := true } d) z z')
    fun d w w' z z' => rfl

/-- The initial cores satisfy the invariant, with honest opposite keys. -/
theorem initCore_invB (cfg : HybCfg) (hopp : cfg.opp = .honest) :
    ∀ c ∈ (initCore P keyS cfg).eval.support, InvB c := by
  intro c hc
  rw [initCore, ProbComp.eval_map] at hc
  obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
  obtain ⟨prog, refresh, opp, vL, bL, back, cons⟩ := cfg
  cases hopp
  exact ⟨rfl, fun lab hl => by cases hl⟩

end BInit

/-! ### The flat check and step 6a -/

section Flat

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins)
  (scfg : SimConfig P)

/-- The initial cores of the flat machine are those of `initCore`. -/
theorem flat_init_support (kn : Knobs) (cfg : HybCfg) :
    ∀ s : Core P × P.BindTable, s ∈ (SFlat P keyS scfg kn cfg).init.eval.support →
      s.1 ∈ (initCore P keyS cfg).eval.support := by
  intro s hs
  change s ∈ ((ProbComp.uniform P.BindTable >>= fun Hb => initCore P keyS cfg >>= fun c =>
    pure (c, Hb)) : ProbComp (Core P × P.BindTable)).eval.support at hs
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
  obtain ⟨Hb, -, hs⟩ := hs
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hs
  obtain ⟨c, hc, hs⟩ := hs
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hs
  subst hs
  exact hc

/-- **The `hashTable` check of step 6a for the coins**: `run_eq_of_kernel` applied to the flat
machines, for every configuration with honest opposite keys and every knob. -/
theorem bLazy_flat_run (kn : Knobs) (cfg : HybCfg) (hopp : cfg.opp = .honest) {WZ : Type}
    [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (SFlat P keyS scfg kn { cfg with bLazy := false }).run Z ρ =
      (SFlat P keyS scfg kn { cfg with bLazy := true }).run Z ρ := by
  refine QMachine.run_eq_of_kernel (SFlat P keyS scfg kn { cfg with bLazy := false })
    (SFlat P keyS scfg kn { cfg with bLazy := true }) (fun s => InvB s.1) (flatK μB) ?_ ?_
    (flat_init keyS scfg kn kn _ _ μB (bLazy_init keyS cfg hopp)) ?_ Z ρ
  · intro q s hs τ oracle t
    exact bLazy_flat_step scfg kn q s hs τ oracle t
  · intro q s hs τ oracle t r s' t' h
    exact bLazy_flat_keep scfg kn q s hs τ oracle t r s' t' h
  · intro s hs
    have h1 := flat_init_support keyS scfg kn { cfg with bLazy := true } s hs
    exact initCore_invB keyS { cfg with bLazy := true } hopp s.1 h1

/-- **Step 6a**: hybrid 5 and hybrid 5 with lazy `v`, `b` and `ab` (`h5L`) run alike, with the
packet hash, for every knob. -/
theorem step6a (kn : Knobs) {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    {α : Type} (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((SFix P keyS scfg kn HybCfg.h5).comp (hashTable P)).run Z ρ =
      ((SFix P keyS scfg kn HybCfg.h5L).comp (hashTable P)).run Z ρ := by
  rw [SFix_comp_eq, SFix_comp_eq]
  exact (vLazy_flat_run keyS scfg kn HybCfg.h5 Z ρ).trans
    (bLazy_flat_run keyS scfg kn { HybCfg.h5 with vLazy := true } rfl Z ρ)

end Flat

end QromOT.BatchOTq.Sender.Back
