module

public import EchoOT.BatchOTq.Passive.Prog.Draws
public import EchoOT.BatchOTq.Receiver.Bind.Kernel

/-!
# Step 6 of the passive chain: the cells unprogrammed, the flight-6 pads lazy

`step6P`: the hybrids `POuter … (PCfg.h5 P)` and `POuter … (PCfg.h6 P)` run every program alike,
in two exact steps.

* **`h5` → `h6p`, equal initial laws** (`init_h5_h6p`). The two configurations differ only in
  `prog`: `h5` programs the four address cells of every row at the nonce with the uniform keys `K`
  (`keys = uniform`), `h6p` leaves the table `T₀`. The state of `h6p` reads the nonce only through
  flight 1 `firstFlight n`, and reads neither its pads `firstPads n` nor `K`; so for a fixed
  flight 1 the change of variables A5 (`uniformProgram_bind`, the PMF form of the vendored
  `uniformProgram`, from `Ideal.progEquiv`) replaces the programmed table by a uniform one. Two
  machines with the same activations and equal initial laws run alike (`QMachine.run_eq_bind`).
* **`h6p` → `h6`, a kernel step** (`QMachine.run_eq_of_kernel`). The two configurations differ only
  in `lazyU`: `h6p` holds the uniform flight-6 pads `U` in the slot `pad` from `init`, `h6` draws
  them at the flight-6 activation (`drawOpt`). The kernel `μU` fills an empty slot with uniform
  pads. It intertwines every activation (`netC_kernel`, `kstep6`, no invariant): the activations
  other than flight 6 neither read nor write the slot (`netC_frame`), and the flight-6 activation of
  `h6` writes the pads it drew. The initial laws: `U` is the last draw of `drawAll` and is read by
  `h6p` only (`drawAll_resampleU`).

## Main results

* `init_h5_h6p`, `step6p`: `h5` → `h6p`.
* `μU`, `netC_kernel`, `kstep6`, `lazyU_init`, `step6u`: `h6p` → `h6`.
* `step6P`, `step6P_comp`: `h5` → `h6`, and the same in front of any machine (the adversary lifted
  past the party port, `PassiveCase`'s environment form).
-/

@[expose] public section

namespace EchoOT.BatchOTq.Passive.Prog

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOT.Passive EchoOT.BatchOT.Passive.Proofs
  EchoOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)
open EchoOT.BatchOTq.Receiver.Bind (KStep kstep_sample kstep_query)

variable {P : Params}

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

/-- Flight 1 of the nonce with flight `f1` is `f1`. -/
theorem firstFlight_nonceOf (f1 : P.Flight1) (z : P.Row → ZMod 2 → P.Pad) :
    firstFlight (Ideal.nonceOf f1 z) = f1 := rfl

/-! ### `h5` → `h6p`: the cells unprogrammed -/

section Prog

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)

/-- **The initial laws of `h5` and `h6p` are equal** (A5). -/
theorem init_h5_h6p :
    (drawAll P encS keyS H).eval.map (eagerOf H (PCfg.h5 P)) =
      (drawAll P encS keyS H).eval.map (eagerOf H (PCfg.h6p P)) := by
  rw [drawAll_map_eq, drawAll_map_eq]
  refine congrArg _ (funext fun Hb => congrArg _ (funext fun b => congrArg _ (funext fun kc => ?_)))
  let Ψ : P.Table → P.Flight1 → PMF (PSt P) := fun T f1 =>
    (𝒰 P.Seed).bind fun ρ => (𝒰 P.OutSeed).bind fun ab => (sendCoinsS P encS).eval.bind fun sc =>
      (𝒰 (P.Row → ZMod 2 → H.Tail)).bind fun tl => (𝒰 (Fin P.n → ZMod 2)).bind fun c =>
      (𝒰 (P.Check → ZMod 2 → ZMod 2)).bind fun W => (𝒰 (Fin P.n → ZMod 2 → P.M)).bind fun U =>
      PMF.pure (eagerOf H (PCfg.h6p P) ⟨T, Hb, Ideal.nonceOf f1 0, b, kc, 0, ρ, ab, sc, tl, c, W,
          U⟩)
  calc _ = (𝒰 P.Table).bind fun T₀ => (𝒰 (FirstNonce P)).bind fun n =>
          (𝒰 (P.Row → ZMod 2 → P.Key)).bind fun K =>
            Ψ (programFirst T₀ (firstFlight n) (firstPads n) K) (firstFlight n) := rfl
    _ = (𝒰 P.Table).bind fun T₀ => (𝒰 P.Flight1).bind fun f1 =>
          (𝒰 (P.Row → ZMod 2 → P.Pad)).bind fun z => (𝒰 (P.Row → ZMod 2 → P.Key)).bind fun K =>
            Ψ (programFirst T₀ f1 z K) f1 :=
        congrArg _ (funext fun T₀ => uniform_nonce_bind _)
    _ = (𝒰 P.Flight1).bind fun f1 => (𝒰 P.Table).bind fun T₀ =>
          (𝒰 (P.Row → ZMod 2 → P.Pad)).bind fun z => (𝒰 (P.Row → ZMod 2 → P.Key)).bind fun K =>
            Ψ (programFirst T₀ f1 z K) f1 := PMF.bind_comm _ _ _
    _ = (𝒰 P.Flight1).bind fun f1 => (𝒰 P.Table).bind fun T => Ψ T f1 :=
        congrArg _ (funext fun f1 => uniformProgram_bind f1 fun T => Ψ T f1)
    _ = (𝒰 P.Table).bind fun T => (𝒰 P.Flight1).bind fun f1 => Ψ T f1 := PMF.bind_comm _ _ _
    _ = (𝒰 P.Table).bind fun T₀ => (𝒰 (FirstNonce P)).bind fun n =>
          (𝒰 (P.Row → ZMod 2 → P.Key)).bind fun _ => Ψ T₀ (firstFlight n) := by
        refine congrArg _ (funext fun T₀ => ?_)
        rw [uniform_nonce_bind]
        simp only [firstFlight_nonceOf, PMF.bind_const]
    _ = _ := rfl

/-- The initial laws of the machines `h5` and `h6p` are equal. -/
theorem step6p_init :
    (POuter P encS keyS H (PCfg.h5 P)).init.eval = (POuter P encS keyS H (PCfg.h6p P)).init.eval :=
        by
  show (init₀ P encS keyS H (PCfg.h5 P)).eval = (init₀ P encS keyS H (PCfg.h6p P)).eval
  rw [init₀_eval, init₀_eval, init_h5_h6p]

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **`h5` → `h6p`**: the cells unprogrammed; every program runs alike. -/
theorem step6p (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (POuter P encS keyS H (PCfg.h5 P)).run Y ρ = (POuter P encS keyS H (PCfg.h6p P)).run Y ρ := by
  rw [QMachine.run_eq_bind, QMachine.run_eq_bind, step6p_init]
  rfl

end Prog

/-! ### `h6p` → `h6`: the flight-6 pads drawn at the flight-6 activation -/

/-- The state `s` with the flight-6 pad slot `x`. -/
def setPad (s : PSt P) (x : Option (Fin P.n → ZMod 2 → P.M)) : PSt P := { s with pad := x }

/-- The state `s` with an empty pad slot filled with `O`; a filled slot is kept. -/
def fillPad (s : PSt P) (O : Fin P.n → ZMod 2 → P.M) : PSt P := setPad s (some (s.pad.getD O))

/-- **The kernel of step 6**: an empty flight-6 pad slot filled with uniform pads. -/
noncomputable def μU (s : PSt P) : PMF (PSt P) := (𝒰 (Fin P.n → ZMod 2 → P.M)).map (fillPad s)

/-- **A classical activation that neither reads nor writes the pad slot** intertwines with the
kernel. -/
theorem netC_kernel_of_frame (q : NetQ P) (s : PSt P)
    (h : ∀ x, netC q (setPad s x) = (fun r => (r.1, setPad r.2 x)) <$> netC q s) :
    (𝒰 (Fin P.n → ZMod 2 → P.M)).bind (fun z => (netC q (fillPad s z)).eval) =
      (netC q s).eval.bind fun x => (𝒰 (Fin P.n → ZMod 2 → P.M)).map fun z => (x.1, fillPad x.2 z)
          := by
  have hs : netC q s = (fun r => (r.1, setPad r.2 s.pad)) <$> netC q s := h s.pad
  conv_rhs => rw [hs, ProbComp.eval_map, PMF.bind_map]
  simp only [fillPad, h, ProbComp.eval_map]
  exact bind_map_comm _ _ _

/-- **Every classical activation intertwines with the kernel `μU`**: all but flight 6 by
`netC_kernel_of_frame`; at flight 6 the pads read from the filled slot are the pads `h6` draws. -/
theorem netC_kernel (q : NetQ P) (s : PSt P) :
    (𝒰 (Fin P.n → ZMod 2 → P.M)).bind (fun z => (netC q (fillPad s z)).eval) =
      (netC q s).eval.bind fun x => (𝒰 (Fin P.n → ZMod 2 → P.M)).map fun z => (x.1, fillPad x.2 z)
          := by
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
          cases pad with
          | none =>
            simp only [netC, sendStep, fillPad, setPad, drawOpt, Option.getD, ↓reduceIte,
              ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind,
              PMF.bind_bind, map_fun_const]
          | some O =>
            simp only [netC, sendStep, fillPad, setPad, drawOpt, Option.getD, ↓reduceIte,
              ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const,
              map_fun_const]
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
                simp only [netC, recvStep, setPad, fin_one_eq_zero, ↓reduceIte, hacc, map_pure]
            | true =>
              exact netC_kernel_of_frame _ _ fun x => by
                simp only [netC, recvStep, setPad, fin_one_eq_zero, ↓reduceIte, hacc, map_bind,
                  map_pure]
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
                simp only [netC, recvStep, setPad, fin_one_eq_zero, ↓reduceIte, hr, map_pure]
            | none =>
              cases msgs <;>
                exact netC_kernel_of_frame _ _ fun x => by
                  simp only [netC, recvStep, setPad, fin_one_eq_zero, ↓reduceIte, hr, map_pure]
      | wait2 | done _ | aborted =>
        cases sout with
        | none => exact netC_kernel_of_frame _ _ fun x => rfl
        | some m => cases m <;> exact netC_kernel_of_frame _ _ fun x => rfl
  · exact netC_kernel_of_frame _ _ fun x => rfl
  · exact netC_kernel_of_frame _ _ fun x => rfl
  · exact netC_kernel_of_frame _ _ fun x => rfl

/-- A party input does not touch the pad slot. -/
private theorem inputP_fillPad (i : Fin 2) (x : BatchInput P) (s : PSt P)
    (z : Fin P.n → ZMod 2 → P.M) :
    inputP i x (fillPad s z) = ((inputP i x s).1, fillPad (inputP i x s).2 z) := by
  obtain ⟨e, corr, pad, σ, msgs, rph, sph, rout, sout⟩ := s
  rcases fin_two_cases i with rfl | rfl <;> cases x <;> cases σ <;> cases msgs <;> rfl

section Lazy

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)

/-- **The kernel step of step 6, every activation**: the step hypothesis of
`QMachine.run_eq_of_kernel` from `h6` to `h6p` with the kernel `μU`, at every port, from every
state, against every stateful oracle (no invariant). -/
theorem kstep6 (q : PIdx P) (s : PSt P) :
    KStep (POuter P encS keyS H (PCfg.h6p P)) (POuter P encS keyS H (PCfg.h6 P)) μU q s := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · exact kstep_pure_fill encS keyS H (PCfg.h6p P) (PCfg.h6 P) fillPad
      (.inl (i, x)) s (fun s₁ => inputP i x s₁) (fun _ => rfl)
      (inputP_fillPad i x s)
  · exact kstep_pure_fill encS keyS H (PCfg.h6p P) (PCfg.h6 P) fillPad
      (.inr (.inl (i, x))) s (fun s₁ => (Sum.inl none, s₁))
      (fun _ => rfl) (fun _ => rfl)
  · show KStep (POuter P encS keyS H (PCfg.h6p P)) (POuter P encS keyS H (PCfg.h6 P))
      (fun s => (𝒰 (Fin P.n → ZMod 2 → P.M)).map (fillPad s)) _ s
    rcases q with i | i | ⟨i, m⟩ | cq
    · exact kstep_sample (POuter P encS keyS H (PCfg.h6p P)) (POuter P encS keyS H (PCfg.h6 P))
        (𝒰 (Fin P.n → ZMod 2 → P.M)) fillPad (.inr (.inr (.deliver i))) s Sum.inr
        (fun s₁ => netC (.deliver i) s₁) (netC (.deliver i) s) (fun _ => rfl) rfl
        (netC_kernel _ s)
    · exact kstep_sample (POuter P encS keyS H (PCfg.h6p P)) (POuter P encS keyS H (PCfg.h6 P))
        (𝒰 (Fin P.n → ZMod 2 → P.M)) fillPad (.inr (.inr (.read i))) s Sum.inr
        (fun s₁ => netC (.read i) s₁) (netC (.read i) s) (fun _ => rfl) rfl
        (netC_kernel _ s)
    · exact kstep_sample (POuter P encS keyS H (PCfg.h6p P)) (POuter P encS keyS H (PCfg.h6 P))
        (𝒰 (Fin P.n → ZMod 2 → P.M)) fillPad (.inr (.inr (.inject i m))) s Sum.inr
        (fun s₁ => netC (.inject i m) s₁) (netC (.inject i m) s) (fun _ => rfl) rfl
        (netC_kernel _ s)
    · cases cq with
      | mainQuery =>
        exact kstep_query (POuter P encS keyS H (PCfg.h6p P)) (POuter P encS keyS H (PCfg.h6 P))
          (𝒰 (Fin P.n → ZMod 2 → P.M)) fillPad (.inr (.inr (.ro .mainQuery))) s
          (mainGateOp P s.e.T Function.Embedding.inr) (.inr none) (fun _ => rfl) rfl
      | bindQuery =>
        exact kstep_query (POuter P encS keyS H (PCfg.h6p P)) (POuter P encS keyS H (PCfg.h6 P))
          (𝒰 (Fin P.n → ZMod 2 → P.M)) fillPad (.inr (.inr (.ro .bindQuery))) s
          (bindGateOp P s.e.Hb Function.Embedding.inr) (.inr none) (fun _ => rfl) rfl

/-- **The last draw of `drawAll`, resampled**: a function of the draws that reads the pads `U` only
through its second argument may take fresh uniform pads instead. -/
theorem drawAll_resampleU {β : Type} (Ψ : Draws P H → (Fin P.n → ZMod 2 → P.M) → β)
    (hΨ : ∀ d w z, Ψ { d with U := w } z = Ψ d z) :
    (drawAll P encS keyS H).eval.map (fun d => Ψ d d.U) =
      (drawAll P encS keyS H).eval.bind fun d => (𝒰 (Fin P.n → ZMod 2 → P.M)).map (Ψ d) := by
  have hb : (drawAll P encS keyS H).eval.bind (fun d => (𝒰 (Fin P.n → ZMod 2 → P.M)).map (Ψ d)) =
      ((drawAll P encS keyS H).eval.map fun d => (𝒰 (Fin P.n → ZMod 2 → P.M)).map (Ψ d)).bind id :=
    by rw [PMF.bind_map]; rfl
  rw [hb, drawAll_map_eq, drawAll_map_eq]
  simp only [PMF.bind_bind, PMF.pure_bind, id]
  iterate 12 refine congrArg _ (funext fun _ => ?_)
  have hlast : ∀ (m : (Fin P.n → ZMod 2 → P.M) → Draws P H),
      (∀ U z, Ψ (m U) z = Ψ (m z) z) →
      ((𝒰 (Fin P.n → ZMod 2 → P.M)).bind fun U => PMF.pure (Ψ (m U) U)) =
        (𝒰 (Fin P.n → ZMod 2 → P.M)).bind fun U => (𝒰 (Fin P.n → ZMod 2 → P.M)).map (Ψ (m U)) := by
    intro m hm
    have : (fun U => (𝒰 (Fin P.n → ZMod 2 → P.M)).map (Ψ (m U))) =
        fun _ => (𝒰 (Fin P.n → ZMod 2 → P.M)).map fun z => Ψ (m z) z :=
      funext fun U => congrArg (PMF.map · _) (funext fun z => hm U z)
    rw [this, PMF.bind_const, ← PMF.bind_pure_comp]
    rfl
  exact hlast _ fun U z => (hΨ _ z z).symm

/-- **The initial laws of step 6's kernel step**: the law of `h6p` is the law of `h6` followed by
the kernel `μU`. -/
theorem lazyU_init :
    (POuter P encS keyS H (PCfg.h6p P)).init.eval =
      (POuter P encS keyS H (PCfg.h6 P)).init.eval.bind μU := by
  show (init₀ P encS keyS H (PCfg.h6p P)).eval = (init₀ P encS keyS H (PCfg.h6 P)).eval.bind μU
  rw [init₀_eval, init₀_eval, PMF.bind_map]
  exact drawAll_resampleU encS keyS H (fun d z => setPad (eagerOf H (PCfg.h6 P) d) (some z))
    fun d w z => rfl

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **`h6p` → `h6`**: the flight-6 pads drawn at the flight-6 activation; every program runs
alike. -/
theorem step6u (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (POuter P encS keyS H (PCfg.h6p P)).run Y ρ = (POuter P encS keyS H (PCfg.h6 P)).run Y ρ :=
  QMachine.run_eq_of_kernel (POuter P encS keyS H (PCfg.h6p P)) (POuter P encS keyS H (PCfg.h6 P))
    (fun _ => True) μU (fun q s _ _ oracle t => kstep6 encS keyS H q s oracle t)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial) (lazyU_init encS keyS H) (fun _ _ => trivial) Y ρ

/-- **Step 6**: `h5` and `h6` run every program alike. -/
theorem step6P (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (POuter P encS keyS H (PCfg.h5 P)).run Y ρ = (POuter P encS keyS H (PCfg.h6 P)).run Y ρ :=
  (step6p encS keyS H Y ρ).trans (step6u encS keyS H Y ρ)

/-- **Step 6 in front of any machine**, for example the adversary lifted past the party port
(`PassiveCase`'s environment form `((A κ ∅).liftRight …).comp M`). -/
theorem step6P_comp {OA ιE : Type} [Wires OA] {LE E : ιE → Type}
    (Adv : QMachine OA (RLend P) (RSpec P) LE E) {β : Type}
    (Z : ProbOracleComp (QPorts WZ LE E) β) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (Adv.comp (POuter P encS keyS H (PCfg.h5 P))).run Z ρ =
      (Adv.comp (POuter P encS keyS H (PCfg.h6 P))).run Z ρ :=
  QMachine.run_comp_congr Adv (fun Y σ => step6P encS keyS H Y σ) Z ρ

end Lazy

end EchoOT.BatchOTq.Passive.Prog
