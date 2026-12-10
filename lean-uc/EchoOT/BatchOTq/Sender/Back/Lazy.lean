import EchoOT.BatchOTq.Sender.Back.Ports

/-!
# Step 6a: the lazy slice `v` and the lazy coins `b`, `ab`

**The slice (`vLazy`).** The kernel `μV` fills a lazy slot with a uniform slice (`fillV`). It
intertwines the handlers (`vLazy_step`, at every port and against every stateful oracle; no
invariant) and the initial laws (`vLazy_init`, for every configuration): the hybrid with
`vLazy := false` and the one with `vLazy := true` are related by `run_eq_of_kernel`
(`vLazy_flat_run` with the packet hash `hashTable P`).

**The coins (`bLazy`).** See the second half.
-/

namespace EchoOT.BatchOTq.Sender.Back

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOTq.Sender EchoOT.BatchOT.CorruptSender
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

/-! ### Resampling a draw of `drawAll` -/

section Draws

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins)

variable (P) in
/-- The draws of `drawAll` after the slice. -/
abbrev Rest : Type :=
  FirstNonce P × (P.Row → ZMod 2) × (P.Row × ZMod 2 → P.KeyCoins) × (P.Row → P.Key) × P.Seed ×
    P.OutSeed

variable (P) in
/-- The law of the draws after the slice. -/
noncomputable def restLaw : PMF (Rest P) :=
  (𝒰 (FirstNonce P)).bind fun n => (𝒰 (P.Row → ZMod 2)).bind fun b =>
    (samplePi (ι := P.Row × ZMod 2) keyS).eval.bind fun k => (𝒰 (P.Row → P.Key)).bind fun K =>
      (𝒰 P.Seed).bind fun ρ => (𝒰 P.OutSeed).bind fun ab => PMF.pure (n, b, k, K, ρ, ab)

/-- The draws from the main table, the slice and the rest. -/
def mkD (T₀ v : P.Table) (r : Rest P) : Draws P :=
  ⟨T₀, v, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2⟩

theorem drawAll_eval :
    (drawAll P keyS).eval = (𝒰 P.Table).bind fun T₀ => (𝒰 P.Table).bind fun v =>
      (restLaw P keyS).bind fun r => PMF.pure (mkD T₀ v r) := by
  simp only [drawAll, restLaw, mkD, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]

/-- **The slice of `drawAll` resampled**: a function of the draws that reads the slice only
through its second argument may take a fresh uniform slice instead. -/
theorem drawAll_resampleV {β : Type} (Ψ : Draws P → P.Table → β)
    (hΨ : ∀ d w z, Ψ { d with v := w } z = Ψ d z) :
    (drawAll P keyS).eval.map (fun d => Ψ d d.v) =
      (drawAll P keyS).eval.bind fun d => (𝒰 P.Table).map (Ψ d) := by
  rw [drawAll_eval]
  simp only [PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
  refine congrArg _ (funext fun T₀ => ?_)
  have h1 : ∀ v r, (𝒰 P.Table).map (Ψ (mkD T₀ v r)) =
      (𝒰 P.Table).bind fun z => PMF.pure (Ψ (mkD T₀ z r) z) := fun v r => by
    show (𝒰 P.Table).bind (PMF.pure ∘ Ψ (mkD T₀ v r)) = _
    refine congrArg _ (funext fun z => ?_)
    rw [Function.comp_apply, ← hΨ (mkD T₀ z r) v z]
    rfl
  simp only [h1]
  conv_rhs => rw [PMF.bind_const, PMF.bind_comm (restLaw P keyS)]
  rfl

end Draws

/-! ### The kernel of the slice -/

/-- The refresh slot after the fill with `z`: a lazy slot takes `z`. -/
def vFill : VSlot P → P.Table → VSlot P
  | .lazy, z => .eager z
  | .off, _ => .off
  | .eager v, _ => .eager v

/-- The core with its lazy slot filled with `z`. -/
def fillV (c : Core P) (z : P.Table) : Core P := setV c (vFill c.vS z)

theorem vFill_of_ne (x : VSlot P) (hx : x ≠ .lazy) (z : P.Table) : vFill x z = x := by
  cases x
  · rfl
  · rfl
  · exact absurd rfl hx

theorem upd_vS (via : Option (Flight P)) (c : Core P) : (upd via c).vS = c.vS := by
  cases via <;> rfl

theorem inputCore_setV (x : BatchInput P) (c : Core P) (w : VSlot P) :
    inputCore x (setV c w) = ((inputCore x c).1, setV (inputCore x c).2 w) := by
  obtain ⟨T, pr, vS, n, b, k, K, ρ, ab, σ', ph, out, sOut, cut, dec, mark, fl₁, fl₂, fin⟩ := c
  cases x <;> (rcases σ' with _ | σ) <;> rfl

section VLazy

variable [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)

/-- **The kernel of step 6a for the slice**: a lazy slot filled with a uniform slice. -/
noncomputable def μV (c : Core P) : PMF (Core P) := (𝒰 P.Table).map (fillV c)

omit [Nonempty P.OutSeed] in
theorem mem_μV {c s₁ : Core P} (h : s₁ ∈ (μV c).support) : ∃ z, s₁ = fillV c z := by
  obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact ⟨z, rfl⟩

omit [Nonempty P.OutSeed] in
theorem μV_of_ne (c : Core P) (hc : c.vS ≠ .lazy) : μV c = PMF.pure c := by
  have : fillV c = Function.const P.Table c :=
    funext fun z => by
      show setV c (vFill c.vS z) = c
      rw [vFill_of_ne _ hc]
      rfl
  rw [μV, this, PMF.map_const]

omit [Nonempty P.OutSeed] in
/-- A law that commutes with every change of the slot intertwines with `μV`. -/
theorem vFrame_kernel {ρ : Type} (G : Core P → PMF (ρ × Core P)) (c : Core P)
    (hG : ∀ x, G (setV c x) = (G c).map fun r => (r.1, setV r.2 x)) :
    (μV c).bind G = (G c).bind fun y => (μV y.2).map fun s₁ => (y.1, s₁) := by
  have hsupp : ∀ y ∈ (G c).support, y.2.vS = c.vS := by
    intro y hy
    have h0 := hG c.vS
    rw [setV_self] at h0
    rw [h0] at hy
    obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    rfl
  calc (μV c).bind G
      = (𝒰 P.Table).bind fun z => (G c).bind fun r => PMF.pure (r.1, setV r.2 (vFill c.vS z)) := by
        rw [μV, PMF.bind_map]
        refine congrArg _ (funext fun z => ?_)
        rw [Function.comp_apply, fillV, hG]
        rfl
    _ = (G c).bind fun r => (𝒰 P.Table).bind fun z => PMF.pure (r.1, setV r.2 (vFill c.vS z)) :=
        PMF.bind_comm _ _ _
    _ = _ := by
        refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
        rw [μV, PMF.map_comp]
        show _ = (𝒰 P.Table).bind fun z => PMF.pure (y.1, setV y.2 (vFill y.2.vS z))
        rw [hsupp y hy]

omit [Nonempty P.OutSeed] in
/-- Flight 3 at the kernel: the slice drawn at the activation is the slice drawn at `init`
(`front3_lazy`). -/
theorem front3_vkernel (c : Core P) (h : P.Flight2) (e : Option P.Packet) :
    (μV c).bind (fun s₁ => (front3 s₁ h e).eval) =
      (front3 c h e).eval.bind fun y => (μV y.2).map fun s₁ => (y.1, s₁) := by
  have hR : (front3 c h e).eval.bind (fun y => (μV y.2).map fun s₁ => (y.1, s₁)) =
      (front3 c h e).eval := by
    conv_rhs => rw [← PMF.bind_pure (front3 c h e).eval]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
    have hy' : y.2.vS ≠ .lazy := by
      rw [front3_vS c h e y hy]
      exact fun h => by cases h
    rw [μV_of_ne _ hy', PMF.pure_map]
  rw [hR]
  by_cases hv : c.vS = .lazy
  · have hfill : fillV c = fun z => setV c (.eager z) :=
      funext fun z => by
        show setV c (vFill c.vS z) = _
        rw [hv]
        rfl
    have hc : setV c .lazy = c := by
      rw [← hv]
      exact setV_self c
    have := congrArg ProbComp.eval (front3_lazy c h e)
    rw [ProbComp.eval_bind, ProbComp.eval_uniform] at this
    rw [μV, hfill, PMF.bind_map]
    refine this.trans ?_
    show (front3 (setV c .lazy) h e).eval = _
    rw [hc]
  · rw [μV_of_ne c hv, PMF.pure_bind]

/-- Every leaf at the kernel of the slice. -/
theorem leaf_vkernel (kn : Knobs) (r : Route P) (c : Core P) (a : HAns P) :
    (μV c).bind (fun s₁ => (leaf scfg kn r s₁ a).eval) =
      (leaf scfg kn r c a).eval.bind fun y => (μV y.2).map fun s₁ => (y.1, s₁) := by
  cases r with
  | stall via =>
    exact vFrame_kernel _ c fun x => by
      simp only [leaf, ProbComp.eval_pure, PMF.pure_map, upd_setV]
  | ret r =>
    exact vFrame_kernel _ c fun x => by simp only [leaf, ProbComp.eval_pure, PMF.pure_map]
  | f1 =>
    exact vFrame_kernel _ c fun x => by
      simp only [leaf, ProbComp.eval_pure, PMF.pure_map, front1_setV]
  | f3 via h =>
    have hμ : (μV c).map (upd via) = μV (upd via c) := by
      rw [μV, μV, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun z => ?_)
      show upd via (setV c (vFill c.vS z)) = setV (upd via c) (vFill (upd via c).vS z)
      rw [upd_setV, upd_vS]
    show (μV c).bind (fun s₁ => (front3 (upd via s₁) h a.1).eval) =
      (front3 (upd via c) h a.1).eval.bind _
    rw [← front3_vkernel, ← hμ, PMF.bind_map]
    rfl
  | dec via h f4 σ =>
    exact vFrame_kernel _ c fun x => by simp only [leaf, upd_setV, decision_setV]
  | f6 via lab σ f6 =>
    exact vFrame_kernel _ c fun x => by
      simp only [leaf, ProbComp.eval_pure, PMF.pure_map, upd_setV, flight6Core_setV]

/-- Every classical activation at the kernel of the slice. -/
theorem netStepC_vkernel (kn : Knobs) (c : Core P) (nq : NetQ P) (a : HAns P) :
    (μV c).bind (fun s₁ => (netStepC scfg kn s₁ nq a).eval) =
      (netStepC scfg kn c nq a).eval.bind fun y => (μV y.2).map fun s₁ => (y.1, s₁) := by
  rw [Cslib.Probability.PMF.bind_congr_on_support _ _
      (fun s₁ => (leaf scfg kn (route c nq) s₁ a).eval) fun s₁ hs₁ => by
        obtain ⟨z, rfl⟩ := mem_μV hs₁
        rw [netStepC_eq_leaf]
        rfl,
    netStepC_eq_leaf]
  exact leaf_vkernel scfg kn _ c a

/-- **Step 6a for the slice, the handlers**: the `step` hypothesis of `run_eq_of_kernel` at every
port and every core, against every stateful oracle, with the kernel `μV` (the knobs are the same
on both sides; the configurations differ only at `init`). -/
theorem vLazy_step (kn : Knobs) (q : RIdx P) (c : Core P) :
    KStepH (fun s => (coreHandle scfg kn q).run s) (fun s => (coreHandle scfg kn q).run s) μV c :=
  coreHandle_kstep scfg kn kn μV c
    (fun s₁ hs₁ => by
      obtain ⟨z, rfl⟩ := mem_μV hs₁
      rfl)
    (fun s₁ hs₁ nq => by
      obtain ⟨z, rfl⟩ := mem_μV hs₁
      rfl)
    (fun x => vFrame_kernel (fun s₁ => PMF.pure (inputCore x s₁)) c fun w => by
      simp only [inputCore_setV, PMF.pure_map])
    (fun nq a => netStepC_vkernel scfg kn c nq a) q

/-- The same step for the flat machine (with `hashTable P`). -/
theorem vLazy_flat_step (kn : Knobs) (q : RIdx P) (s : Core P × P.BindTable) :
    KStepH (fun s => (flatCore P scfg kn q).run s) (fun s => (flatCore P scfg kn q).run s)
      (flatK μV) s :=
  flatCore_kstep scfg kn kn μV s
    (fun s₁ hs₁ => by
      obtain ⟨z, rfl⟩ := mem_μV hs₁
      rfl)
    (fun s₁ hs₁ nq => by
      obtain ⟨z, rfl⟩ := mem_μV hs₁
      rfl)
    (fun x => vFrame_kernel (fun s₁ => PMF.pure (inputCore x s₁)) s.1 fun w => by
      simp only [inputCore_setV, PMF.pure_map])
    (fun nq a => netStepC_vkernel scfg kn s.1 nq a) q

end VLazy

section VInit

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins)

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
/-- The eager core is the lazy core with the slot filled by the drawn slice. -/
theorem coreOf_vEager (cfg : HybCfg) (d : Draws P) :
    coreOf { cfg with vLazy := false } d = fillV (coreOf { cfg with vLazy := true } d) d.v := by
  obtain ⟨prog, refresh, opp, vL, bL, back, cons⟩ := cfg
  cases refresh <;> rfl

/-- **Step 6a for the slice, the initial laws**, for every configuration. -/
theorem vLazy_init (cfg : HybCfg) :
    (initCore P keyS { cfg with vLazy := false }).eval =
      (initCore P keyS { cfg with vLazy := true }).eval.bind μV := by
  simp only [initCore, ProbComp.eval_map, PMF.bind_map]
  rw [funext (coreOf_vEager cfg)]
  exact drawAll_resampleV keyS (fun d z => fillV (coreOf { cfg with vLazy := true } d) z)
    fun d w z => rfl

end VInit

/-! ### The flat check: `run_eq_of_kernel` with the packet hash -/

section Flat

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins)
  (scfg : SimConfig P)

/-- The initial law of the flat machine at a kernel, from that of the core. -/
theorem flat_init (kn₁ kn₂ : Knobs) (cfg₁ cfg₂ : HybCfg) (μ : Core P → PMF (Core P))
    (h : (initCore P keyS cfg₁).eval = (initCore P keyS cfg₂).eval.bind μ) :
    (SFlat P keyS scfg kn₁ cfg₁).init.eval = (SFlat P keyS scfg kn₂ cfg₂).init.eval.bind (flatK μ)
        := by
  simp only [SFlat, ProbComp.eval_bind, ProbComp.eval_pure, h, PMF.bind_bind]
  refine congrArg _ (funext fun Hb => congrArg _ (funext fun c => ?_))
  rw [PMF.pure_bind, flatK]
  rfl

/-- **The `hashTable` check of step 6a for the slice**: `run_eq_of_kernel` applied to the flat
machines, for every configuration and every knob. -/
theorem vLazy_flat_run (kn : Knobs) (cfg : HybCfg) {WZ : Type} [Wires WZ] {Ref : Type}
    [Fintype Ref] [DecidableEq Ref] {α : Type} (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P))
        α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (SFlat P keyS scfg kn { cfg with vLazy := false }).run Z ρ =
      (SFlat P keyS scfg kn { cfg with vLazy := true }).run Z ρ := by
  refine QMachine.run_eq_of_kernel (SFlat P keyS scfg kn { cfg with vLazy := false })
    (SFlat P keyS scfg kn { cfg with vLazy := true }) (fun _ => True) (flatK μV) ?_ ?_
    (flat_init keyS scfg kn kn _ _ μV (vLazy_init keyS cfg)) (fun _ _ => trivial) Z ρ
  · intro q s _ τ oracle t
    exact vLazy_flat_step scfg kn q s τ oracle t
  · intro _ _ _ _ _ _ _ _ _ _
    trivial

/-- The same, for the composite `(SFix kn cfg).comp (hashTable P)`. -/
theorem vLazy_comp_run (kn : Knobs) (cfg : HybCfg) {WZ : Type} [Wires WZ] {Ref : Type}
    [Fintype Ref] [DecidableEq Ref] {α : Type} (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P))
        α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((SFix P keyS scfg kn { cfg with vLazy := false }).comp (hashTable P)).run Z ρ =
      ((SFix P keyS scfg kn { cfg with vLazy := true }).comp (hashTable P)).run Z ρ := by
  rw [SFix_comp_eq, SFix_comp_eq]
  exact vLazy_flat_run keyS scfg kn cfg Z ρ

end Flat

end EchoOT.BatchOTq.Sender.Back
