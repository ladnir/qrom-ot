module

public import QromOT.Security.Passive.Tails.Step3
public import QromOT.Security.Receiver.Bind.Kernel
public import QromOT.Algebra.Passive.Proofs.OutOnto

/-!
# Step 4 of the passive chain: the correction of flight 5 uniform, then lazy

`step4P`: the hybrids `POuter … (PCfg.h3 P)` and `POuter … (PCfg.h4 P)` run every program alike, in
three exact steps.

* **`h3` → `h4z`, equal initial laws** (`eagerOf_h3_h4z`, `step4z`). Every row of the packet has
  both tails replaced, so under `BothTails` the packet carries no label: the honest plaintexts may
  be replaced by zeros (`tailPacket_univ_zero`). The two states are then equal.
* **`h4z` → `h4u`, equal initial laws** (`init_h4z`, `init_h4u`, `step4u`). The correction of
  `h4z` is `π (B lab)` at the true labels `rᵢ + bᵢ Δ` with `π Δ = 1`, that is
  `π (B r) + B b` (`labCorr_trueLabels`); the state reads the raw choice `b` nowhere else, so `b`
  may be drawn afresh (`drawAll_resampleB`), and `b ↦ π (B r) + B b` maps a uniform `b` to a
  uniform vector under `OutOnto` (`uniform_map_affine`). The correction of `h4u` is the uniform
  coin `c`, which the state reads nowhere else (`drawAll_resampleC`). Both laws are the law of
  `h4` followed by the kernel `μC`.
* **`h4u` → `h4`, a kernel step** (`QMachine.run_eq_of_kernel`). `h4u` holds the uniform `c` in
  the slot `corr` from `init`, `h4` draws it at the flight-5 activation (`drawOpt`). The kernel
  `μC` fills an empty slot with a uniform correction. It intertwines every activation
  (`netC_kernel`, `kstep4`, no invariant): the activations other than flight 5 neither read nor
  write the slot (`netC_kernel_of_frame`), and the flight-5 activation of `h4` writes the
  correction it drew.

## Main results

* `eagerOf_h3_h4z`, `step4z`: `h3` → `h4z`.
* `labCorr_trueLabels`, `init_h4z`, `init_h4u`, `step4u`: `h4z` → `h4u`.
* `μC`, `netC_kernel`, `kstep4`, `step4l`: `h4u` → `h4`.
* `step4P`, `step4P_comp`, `step4P_exec`: `h3` → `h4`, alone, in front of any machine, and in
  `PassiveCase`'s environment form.
-/

@[expose] public section

namespace QromOT.BatchOTq.Passive.Tails

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.Passive QromOT.BatchOTq.Passive Cslib
  Cslib.Probability Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Rows (RowHiding)
open QromOT.BatchOTq.Receiver.Bind (KStep kstep_sample kstep_query)
open scoped BigOperators ENNReal

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {P : Params}

/-! ### `h3` → `h4z`: zero labels in the packet -/

/-- **With both tails of every row replaced, the packet carries no label** (`BothTails`). -/
theorem tailPacket_univ_zero [Fintype P.Row] (H : RowHiding P) (hboth : BothTails P H)
    (T : P.Table) (s : SendCoins P) (f1 : P.Flight1) (μ : P.Row → ZMod 2 → P.L)
    (tl : P.Row → ZMod 2 → H.Tail) :
    tailPacket H Finset.univ T s f1 μ tl = tailPacket H Finset.univ T s f1 (fun _ _ => 0) tl := by
  simp only [tailPacket, Finset.mem_univ, ite_true, Prod.mk.injEq, true_and]
  funext j
  exact hboth _ _ _ _ _ _ _ _ _

/-- The state of `h4z`: that of `tails univ` with zero plaintexts in the packet. -/
theorem eagerOf_h4z (H : RowHiding P) (d : Draws P H) :
    eagerOf H (PCfg.h4z P) d =
      tailSt (progT d.T₀ d.n d.K) d.Hb (firstFlight d.n) d.b d.ρ d.ab d.sc
        (tailPacket H Finset.univ (progT d.T₀ d.n d.K) d.sc (firstFlight d.n) (fun _ _ => 0)
          d.tl) :=
  rfl

/-- **`h3` and `h4z` have the same state on every draw** (`BothTails`). -/
theorem eagerOf_h3_h4z (H : RowHiding P) (hboth : BothTails P H) :
    eagerOf H (PCfg.h3 P) = eagerOf H (PCfg.h4z P) := by
  funext d
  rw [eagerOf_h4z, PCfg.h3, eagerOf_tails, tailPacket_univ_zero H hboth]

/-! ### `h4z` → `h4u`: the correction a uniform coin -/

/-- **The correction from the true labels** (L2): with `π Δ = 1`,
`π (B (r + b Δ)) = π (B r) + B b`. -/
theorem labCorr_trueLabels (ab : P.OutSeed) (sc : SendCoins P) (b : P.Row → ZMod 2) (Δ : P.L)
    (hΔ : P.π Δ = 1) :
    labCorr ab (trueLabels sc b Δ) =
      (fun j => P.π (mix (P.outRow ab j) sc.r)) + SenderExtract.Bmap (P.outRow ab) b := by
  funext j
  have h := mix_eff_const (P.outRow ab j) sc.r Δ b
  simp only [labCorr, Pi.add_apply, SenderExtract.Bmap_apply, SenderExtract.Bv]
  change P.π (mix (P.outRow ab j) (eff sc.r (fun _ => Δ) b)) = _
  rw [h, map_add, map_smul, hΔ, smul_eq_mul, mul_one]

/-- The state `s` with the correction slot `o`. -/
def setCorr (s : PSt P) (o : Option (Fin P.n → ZMod 2)) : PSt P := { s with corr := o }

/-- The state `s` with an empty correction slot filled with `c`; a filled slot is kept. -/
def fillC (s : PSt P) (c : Fin P.n → ZMod 2) : PSt P := setCorr s (some (s.corr.getD c))

/-- **The kernel of step 4**: an empty correction slot filled with a uniform correction. -/
noncomputable def μC (s : PSt P) : PMF (PSt P) := (𝒰 (Fin P.n → ZMod 2)).map (fillC s)

/-- The state of `h4u` is that of `h4` with the coin `c` in the correction slot. -/
theorem eagerOf_h4u (H : RowHiding P) (d : Draws P H) :
    eagerOf H (PCfg.h4u P) d = setCorr (eagerOf H (PCfg.h4 P) d) (some d.c) := rfl

/-- The state of `h4z` is that of `h4` with `π (B r) + B b` in the correction slot. -/
theorem eagerOf_h4z_corr (H : RowHiding P) (d : Draws P H) :
    eagerOf H (PCfg.h4z P) d = setCorr (eagerOf H (PCfg.h4 P) d)
      (some ((fun j => P.π (mix (P.outRow d.ab j) d.sc.r)) +
        SenderExtract.Bmap (P.outRow d.ab) d.b)) := by
  rw [← labCorr_trueLabels d.ab d.sc d.b _ (pi_delta _ d.sc d.ρ)]
  rfl

section Init

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)

variable (P) in
/-- The coins drawn after the raw choice `b`. -/
abbrev PostB (H : RowHiding P) : Type :=
  (P.Row → P.KeyCoins) × (P.Row → ZMod 2 → P.Key) × P.Seed × P.OutSeed × SendCoins P ×
    (P.Row → ZMod 2 → H.Tail) × (Fin P.n → ZMod 2) × (P.Check → ZMod 2 → ZMod 2) ×
    (Fin P.n → ZMod 2 → P.M)

/-- The law of the coins drawn after `b`. -/
noncomputable def postB : PMF (PostB P H) :=
  (samplePi keyS).eval.bind fun kc => (𝒰 (P.Row → ZMod 2 → P.Key)).bind fun K =>
    (𝒰 P.Seed).bind fun ρ => (𝒰 P.OutSeed).bind fun ab => (sendCoinsS P encS).eval.bind fun sc =>
      (𝒰 (P.Row → ZMod 2 → H.Tail)).bind fun tl => (𝒰 (Fin P.n → ZMod 2)).bind fun c =>
        (𝒰 (P.Check → ZMod 2 → ZMod 2)).bind fun W => (𝒰 (Fin P.n → ZMod 2 → P.M)).bind fun U =>
          PMF.pure (kc, K, ρ, ab, sc, tl, c, W, U)

/-- The draws from the coins before `b`, `b`, and the coins after it. -/
def mkB (x : P.Table × P.BindTable × FirstNonce P) (b : P.Row → ZMod 2) (y : PostB P H) :
    Draws P H :=
  ⟨x.1, x.2.1, x.2.2, b, y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2.1,
    y.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2.1, y.2.2.2.2.2.2.2.2⟩

/-- **The draws, split at `b`.** -/
theorem drawAll_eval_b :
    (drawAll P encS keyS H).eval =
      ((𝒰 P.Table).bind fun T₀ => (𝒰 P.BindTable).bind fun Hb =>
        (𝒰 (FirstNonce P)).bind fun n => PMF.pure (T₀, Hb, n)).bind fun x =>
        (𝒰 (P.Row → ZMod 2)).bind fun b => (postB encS keyS H).bind fun y =>
          PMF.pure (mkB H x b y) := by
  simp only [drawAll, postB, mkB, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]

/-- The draws from the coins up to `tl`, `c`, and `(W, U)`. -/
def mkC (x : P.Table × P.BindTable × FirstNonce P × (P.Row → ZMod 2) × (P.Row → P.KeyCoins) ×
      (P.Row → ZMod 2 → P.Key) × P.Seed × P.OutSeed × SendCoins P × (P.Row → ZMod 2 → H.Tail))
    (c : Fin P.n → ZMod 2) (y : (P.Check → ZMod 2 → ZMod 2) × (Fin P.n → ZMod 2 → P.M)) :
    Draws P H :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2, c, y.1, y.2⟩

/-- **The draws, split at `c`.** -/
theorem drawAll_eval_c :
    (drawAll P encS keyS H).eval =
      ((𝒰 P.Table).bind fun T₀ => (𝒰 P.BindTable).bind fun Hb =>
        (𝒰 (FirstNonce P)).bind fun n => (𝒰 (P.Row → ZMod 2)).bind fun b =>
        (samplePi keyS).eval.bind fun kc => (𝒰 (P.Row → ZMod 2 → P.Key)).bind fun K =>
        (𝒰 P.Seed).bind fun ρ => (𝒰 P.OutSeed).bind fun ab => (sendCoinsS P encS).eval.bind fun sc
            =>
        (𝒰 (P.Row → ZMod 2 → H.Tail)).bind fun tl =>
          PMF.pure (T₀, Hb, n, b, kc, K, ρ, ab, sc, tl)).bind fun x =>
        (𝒰 (Fin P.n → ZMod 2)).bind fun c =>
          ((𝒰 (P.Check → ZMod 2 → ZMod 2)).bind fun W => (𝒰 (Fin P.n → ZMod 2 → P.M)).bind fun U =>
            PMF.pure (W, U)).bind fun y => PMF.pure (mkC H x c y) := by
  simp only [drawAll, mkC, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]

/-- **The raw choice, resampled**: a function of the draws that reads `b` only through its second
argument may take a fresh uniform `b` instead. -/
theorem drawAll_resampleB {β : Type} (Φ : Draws P H → (P.Row → ZMod 2) → β)
    (hΦ : ∀ d w z, Φ { d with b := w } z = Φ d z) :
    (drawAll P encS keyS H).eval.map (fun d => Φ d d.b) =
      (drawAll P encS keyS H).eval.bind fun d => (𝒰 (P.Row → ZMod 2)).map (Φ d) := by
  rw [drawAll_eval_b]
  exact resample_mid _ _ _ (mkB H) Draws.b (fun _ _ _ => rfl) Φ
    fun x b b' y z => hΦ (mkB H x b' y) b z

/-- **The coin `c`, resampled**: a function of the draws that reads `c` only through its second
argument may take a fresh uniform `c` instead. -/
theorem drawAll_resampleC {β : Type} (Φ : Draws P H → (Fin P.n → ZMod 2) → β)
    (hΦ : ∀ d w z, Φ { d with c := w } z = Φ d z) :
    (drawAll P encS keyS H).eval.map (fun d => Φ d d.c) =
      (drawAll P encS keyS H).eval.bind fun d => (𝒰 (Fin P.n → ZMod 2)).map (Φ d) := by
  rw [drawAll_eval_c]
  exact resample_mid _ _ _ (mkC H) Draws.c (fun _ _ _ => rfl) Φ
    fun x c c' y z => hΦ (mkC H x c' y) c z

/-- **The initial law of `h4u`** is the law of `h4` followed by the kernel `μC`. -/
theorem init_h4u :
    (drawAll P encS keyS H).eval.map (eagerOf H (PCfg.h4u P)) =
      (drawAll P encS keyS H).eval.bind fun d => μC (eagerOf H (PCfg.h4 P) d) :=
  drawAll_resampleC encS keyS H (fun d z => setCorr (eagerOf H (PCfg.h4 P) d) (some z))
    fun _ _ _ => rfl

/-- **The initial law of `h4z`** is the law of `h4` followed by the kernel `μC` (`OutOnto`). -/
theorem init_h4z (honto : OutOnto P) :
    (drawAll P encS keyS H).eval.map (eagerOf H (PCfg.h4z P)) =
      (drawAll P encS keyS H).eval.bind fun d => μC (eagerOf H (PCfg.h4 P) d) := by
  have h := drawAll_resampleB encS keyS H (fun d w => setCorr (eagerOf H (PCfg.h4 P) d)
    (some ((fun j => P.π (mix (P.outRow d.ab j) d.sc.r)) + SenderExtract.Bmap (P.outRow d.ab) w)))
    fun _ _ _ => rfl
  rw [show eagerOf H (PCfg.h4z P) = fun d => setCorr (eagerOf H (PCfg.h4 P) d)
      (some ((fun j => P.π (mix (P.outRow d.ab j) d.sc.r)) +
        SenderExtract.Bmap (P.outRow d.ab) d.b)) from funext (eagerOf_h4z_corr H), h]
  refine congrArg _ (funext fun d => ?_)
  rw [show (fun w => setCorr (eagerOf H (PCfg.h4 P) d)
      (some ((fun j => P.π (mix (P.outRow d.ab j) d.sc.r)) +
        SenderExtract.Bmap (P.outRow d.ab) w))) =
      (fun z => setCorr (eagerOf H (PCfg.h4 P) d) (some z)) ∘
        (fun w => (fun j => P.π (mix (P.outRow d.ab j) d.sc.r)) +
          SenderExtract.Bmap (P.outRow d.ab) w) from rfl,
    ← PMF.map_comp, uniform_map_affine _ (honto d.ab)]
  rfl

end Init

/-! ### `h4u` → `h4`: the correction drawn at the flight-5 activation -/

/-- **A classical activation that neither reads nor writes the correction slot** intertwines with
the kernel. -/
theorem netC_kernel_of_frame (q : NetQ P) (s : PSt P)
    (h : ∀ x, netC q (setCorr s x) = (fun r => (r.1, setCorr r.2 x)) <$> netC q s) :
    (𝒰 (Fin P.n → ZMod 2)).bind (fun z => (netC q (fillC s z)).eval) =
      (netC q s).eval.bind fun x => (𝒰 (Fin P.n → ZMod 2)).map fun z => (x.1, fillC x.2 z) := by
  have hs : netC q s = (fun r => (r.1, setCorr r.2 s.corr)) <$> netC q s := h s.corr
  conv_rhs => rw [hs, ProbComp.eval_map, PMF.bind_map]
  simp only [fillC, h, ProbComp.eval_map]
  exact bind_map_comm _ _ _

/-- **Every classical activation intertwines with the kernel `μC`**: all but flight 5 by
`netC_kernel_of_frame`; at flight 5 the correction read from the filled slot is the correction `h4`
draws. -/
theorem netC_kernel (q : NetQ P) (s : PSt P) :
    (𝒰 (Fin P.n → ZMod 2)).bind (fun z => (netC q (fillC s z)).eval) =
      (netC q s).eval.bind fun x => (𝒰 (Fin P.n → ZMod 2)).map fun z => (x.1, fillC x.2 z) := by
  obtain ⟨e, corr, pad, σ, msgs, rph, sph, rout, sout⟩ := s
  rcases q with i | i | ⟨i, m⟩ | q
  · rcases fin_two_cases i with rfl | rfl
    · cases rout with
      | none => exact netC_kernel_of_frame _ _ fun x => rfl
      | some m =>
        cases sph <;> cases m <;> try exact netC_kernel_of_frame _ _ fun x => rfl
        cases msgs with
        | none => exact netC_kernel_of_frame _ _ fun x => rfl
        | some M =>
          exact netC_kernel_of_frame _ _ fun x => by
            simp only [netC, sendStep, setCorr, ↓reduceIte, map_bind, map_pure]
    · cases rph with
      | start => exact netC_kernel_of_frame _ _ fun x => rfl
      | wait4 =>
        cases sout with
        | none => exact netC_kernel_of_frame _ _ fun x => rfl
        | some m =>
          cases m <;> try exact netC_kernel_of_frame _ _ fun x => rfl
          cases σ with
          | none => exact netC_kernel_of_frame _ _ fun x => rfl
          | some σ =>
            cases hacc : e.acc with
            | false =>
              exact netC_kernel_of_frame _ _ fun x => by
                simp only [netC, recvStep, setCorr, fin_one_eq_zero, ↓reduceIte, hacc, map_pure]
            | true =>
              cases corr with
              | none =>
                simp only [netC, recvStep, fillC, setCorr, drawOpt, Option.getD, fin_one_eq_zero,
                  ↓reduceIte, hacc, ProbComp.eval_bind, ProbComp.eval_pure,
                  ProbComp.eval_uniform, PMF.pure_bind, PMF.bind_bind, map_fun_const]
              | some c₀ =>
                simp only [netC, recvStep, fillC, setCorr, drawOpt, Option.getD, fin_one_eq_zero,
                  ↓reduceIte, hacc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
                  PMF.bind_const, map_fun_const]
      | wait6 =>
        cases sout with
        | none => exact netC_kernel_of_frame _ _ fun x => rfl
        | some m =>
          cases m <;> try exact netC_kernel_of_frame _ _ fun x => rfl
          cases σ with
          | none => exact netC_kernel_of_frame _ _ fun x => rfl
          | some σ =>
            cases hr : e.rPad with
            | some r =>
              exact netC_kernel_of_frame _ _ fun x => by
                simp only [netC, recvStep, setCorr, fin_one_eq_zero, ↓reduceIte, hr, map_pure]
            | none =>
              cases msgs <;>
                exact netC_kernel_of_frame _ _ fun x => by
                  simp only [netC, recvStep, setCorr, fin_one_eq_zero, ↓reduceIte, hr, map_pure]
      | wait2 | done _ | aborted =>
        cases sout with
        | none => exact netC_kernel_of_frame _ _ fun x => rfl
        | some m => cases m <;> exact netC_kernel_of_frame _ _ fun x => rfl
  · exact netC_kernel_of_frame _ _ fun x => rfl
  · exact netC_kernel_of_frame _ _ fun x => rfl
  · exact netC_kernel_of_frame _ _ fun x => rfl

/-- A party input does not touch the correction slot. -/
private theorem inputP_fillC (i : Fin 2) (x : BatchInput P) (s : PSt P) (z : Fin P.n → ZMod 2) :
    inputP i x (fillC s z) = ((inputP i x s).1, fillC (inputP i x s).2 z) := by
  obtain ⟨e, corr, pad, σ, msgs, rph, sph, rout, sout⟩ := s
  rcases fin_two_cases i with rfl | rfl <;> cases x <;> cases σ <;> cases msgs <;> rfl

section Lazy

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)

/-- **The kernel step of step 4, every activation**: the step hypothesis of
`QMachine.run_eq_of_kernel` from `h4` to `h4u` with the kernel `μC`, at every port, from every
state, against every stateful oracle (no invariant). -/
theorem kstep4 (q : PIdx P) (s : PSt P) :
    KStep (POuter P encS keyS H (PCfg.h4u P)) (POuter P encS keyS H (PCfg.h4 P)) μC q s := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · exact kstep_pure_fill encS keyS H (PCfg.h4u P) (PCfg.h4 P) fillC
      (.inl (i, x)) s (fun s₁ => inputP i x s₁) (fun _ => rfl)
      (inputP_fillC i x s)
  · exact kstep_pure_fill encS keyS H (PCfg.h4u P) (PCfg.h4 P) fillC
      (.inr (.inl (i, x))) s (fun s₁ => (Sum.inl none, s₁))
      (fun _ => rfl) (fun _ => rfl)
  · show KStep (POuter P encS keyS H (PCfg.h4u P)) (POuter P encS keyS H (PCfg.h4 P))
      (fun s => (𝒰 (Fin P.n → ZMod 2)).map (fillC s)) _ s
    rcases q with i | i | ⟨i, m⟩ | cq
    · exact kstep_sample (POuter P encS keyS H (PCfg.h4u P)) (POuter P encS keyS H (PCfg.h4 P))
        (𝒰 (Fin P.n → ZMod 2)) fillC (.inr (.inr (.deliver i))) s Sum.inr
        (fun s₁ => netC (.deliver i) s₁) (netC (.deliver i) s) (fun _ => rfl) rfl
        (netC_kernel _ s)
    · exact kstep_sample (POuter P encS keyS H (PCfg.h4u P)) (POuter P encS keyS H (PCfg.h4 P))
        (𝒰 (Fin P.n → ZMod 2)) fillC (.inr (.inr (.read i))) s Sum.inr
        (fun s₁ => netC (.read i) s₁) (netC (.read i) s) (fun _ => rfl) rfl
        (netC_kernel _ s)
    · exact kstep_sample (POuter P encS keyS H (PCfg.h4u P)) (POuter P encS keyS H (PCfg.h4 P))
        (𝒰 (Fin P.n → ZMod 2)) fillC (.inr (.inr (.inject i m))) s Sum.inr
        (fun s₁ => netC (.inject i m) s₁) (netC (.inject i m) s) (fun _ => rfl) rfl
        (netC_kernel _ s)
    · cases cq with
      | mainQuery =>
        exact kstep_query (POuter P encS keyS H (PCfg.h4u P)) (POuter P encS keyS H (PCfg.h4 P))
          (𝒰 (Fin P.n → ZMod 2)) fillC (.inr (.inr (.ro .mainQuery))) s
          (mainGateOp P s.e.T Function.Embedding.inr) (.inr none) (fun _ => rfl) rfl
      | bindQuery =>
        exact kstep_query (POuter P encS keyS H (PCfg.h4u P)) (POuter P encS keyS H (PCfg.h4 P))
          (𝒰 (Fin P.n → ZMod 2)) fillC (.inr (.inr (.ro .bindQuery))) s
          (bindGateOp P s.e.Hb Function.Embedding.inr) (.inr none) (fun _ => rfl) rfl

/-- **The initial laws of step 4's kernel step**: the law of `h4u` is the law of `h4` followed by
the kernel `μC`. -/
theorem lazyC_init :
    (POuter P encS keyS H (PCfg.h4u P)).init.eval =
      (POuter P encS keyS H (PCfg.h4 P)).init.eval.bind μC := by
  show (init₀ P encS keyS H (PCfg.h4u P)).eval = (init₀ P encS keyS H (PCfg.h4 P)).eval.bind μC
  rw [init₀_eval, init₀_eval, PMF.bind_map]
  exact init_h4u encS keyS H

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **`h3` → `h4z`**: zero labels in the packet; every program runs alike (`BothTails`). -/
theorem step4z (hboth : BothTails P H) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (POuter P encS keyS H (PCfg.h3 P)).run Y ρ = (POuter P encS keyS H (PCfg.h4z P)).run Y ρ := by
  have h : (POuter P encS keyS H (PCfg.h3 P)).init.eval =
      (POuter P encS keyS H (PCfg.h4z P)).init.eval := by
    show (init₀ P encS keyS H (PCfg.h3 P)).eval = (init₀ P encS keyS H (PCfg.h4z P)).eval
    rw [init₀_eval, init₀_eval, eagerOf_h3_h4z H hboth]
  rw [QMachine.run_eq_bind, QMachine.run_eq_bind, h]
  rfl

/-- **`h4z` → `h4u`**: the correction a uniform coin; every program runs alike (`OutOnto`). -/
theorem step4u (honto : OutOnto P) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (POuter P encS keyS H (PCfg.h4z P)).run Y ρ = (POuter P encS keyS H (PCfg.h4u P)).run Y ρ := by
  have h : (POuter P encS keyS H (PCfg.h4z P)).init.eval =
      (POuter P encS keyS H (PCfg.h4u P)).init.eval := by
    show (init₀ P encS keyS H (PCfg.h4z P)).eval = (init₀ P encS keyS H (PCfg.h4u P)).eval
    rw [init₀_eval, init₀_eval, init_h4z encS keyS H honto, init_h4u encS keyS H]
  rw [QMachine.run_eq_bind, QMachine.run_eq_bind, h]
  rfl

/-- **`h4u` → `h4`**: the correction drawn at the flight-5 activation; every program runs
alike. -/
theorem step4l (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (POuter P encS keyS H (PCfg.h4u P)).run Y ρ = (POuter P encS keyS H (PCfg.h4 P)).run Y ρ :=
  QMachine.run_eq_of_kernel (POuter P encS keyS H (PCfg.h4u P)) (POuter P encS keyS H (PCfg.h4 P))
    (fun _ => True) μC (fun q s _ _ oracle t => kstep4 encS keyS H q s oracle t)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (lazyC_init encS keyS H) (fun _ _ => trivial) Y ρ

/-- **Step 4**: `h3` and `h4` run every program alike (`BothTails`, `OutOnto`). -/
theorem step4P (hboth : BothTails P H) (honto : OutOnto P)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (POuter P encS keyS H (PCfg.h3 P)).run Y ρ = (POuter P encS keyS H (PCfg.h4 P)).run Y ρ :=
  ((step4z encS keyS H hboth Y ρ).trans (step4u encS keyS H honto Y ρ)).trans
    (step4l encS keyS H Y ρ)

/-- **Step 4 in front of any machine**. -/
theorem step4P_comp (hboth : BothTails P H) (honto : OutOnto P) {OA ιE : Type} [Wires OA]
    {LE E : ιE → Type} (Adv : QMachine OA (RLend P) (RSpec P) LE E) {β : Type}
    (Z : ProbOracleComp (QPorts WZ LE E) β) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (Adv.comp (POuter P encS keyS H (PCfg.h3 P))).run Z ρ =
      (Adv.comp (POuter P encS keyS H (PCfg.h4 P))).run Z ρ :=
  QMachine.run_comp_congr Adv (fun Y σ => step4P encS keyS H hboth honto Y σ) Z ρ

/-- **Step 4, with the adversary in front**, in the form of `PassiveCase`. -/
theorem step4P_exec (hboth : BothTails P H) (honto : OutOnto P)
    {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    {β : Type} (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (POuter P encS keyS H (PCfg.h3 P))).run Z ρ =
      (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (POuter P encS keyS H (PCfg.h4 P))).run Z ρ :=
  step4P_comp encS keyS H hboth honto _ Z ρ

end Lazy

end QromOT.BatchOTq.Passive.Tails
