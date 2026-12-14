module

public import QromOT.Security.Sender.SimS.Sim
public import QromOT.Security.Receiver.Bind.Kernel
public import QromOT.Security.Receiver.Ideal

/-!
# Step 12: the ideal execution with `simS` is hybrid 11

With the sender corrupted, the ideal execution of `fbatchOT` with the adversary `A` in front of the
simulator `simS P keyS scfg` (`Sender/SimS/Sim.lean`) is `A`, lifted past the party port, in front
of hybrid 11, `(SOuter P keyS scfg HybCfg.h11).comp (hashTable P)`.

1. The ideal execution is `A.liftRight` in front of one closed machine `WidS P keyS scfg κ`, the
   simulator lifted past the party port composed with the corruption-routed `fbatchOT`:
   `liftRight_comp` and `run_comp_assoc`, as the receiver's `step8`.
2. `WidS` and `SFlat P keyS scfg HybCfg.h11.knobs HybCfg.h11` (the flat form of hybrid 11) give
   every program the same law, by `QMachine.run_eq_of_kernel` with the deterministic kernel
   `toH11`, from the state of `WidS` (the simulator's and `fbatchOT`'s) to the state of hybrid 11,
   under the invariant `IInv`.
   * `toH11` recovers the receiver's choice `σ` from `fbatchOT`'s `receiverChoice`, its output from
     the pairs that `simS` sent, and the ghosts of hybrid 11 (`cut`, `dec`, `mark`, `flag₁`,
     `flag₂`) from the digest and the opening recorded in the simulator's phase.
   * `IInv`: `fbatchOT` is aborted exactly when the simulated receiver is, delivered and holds the
     sender's pairs exactly when it is done; at `wait6` and `done` the receiver's input is present,
     and at `wait6` the simulator's `fin` is set.

Each `fbatchOT` call of the simulator is one classical step (`fStepS`, `runFrom_callFS`), so every
network activation of `WidS` is a private sample (`runFrom_simNet_*`, `idealNet`).

## Main definitions

* `FqS`, `fStepS`: `fbatchOT`'s ideal protocol at `κ` with `{0}` corrupted, and one call of its
  routed network port.
* `idealRecv`, `idealNet`: the network activations of `WidS`, as samples.
* `WidS`: the closed ideal machine. `toH11`, `IInv`: the kernel and the invariant.

## Main results

* `runFrom_callFS`, `runFrom_sampleS`, `runFrom_simRecv`: the simulator against `fbatchOT`.
* `recv_eq`, `net_eq`: a network activation of hybrid 11 is one of `WidS`, carried by `toH11`.
* `widS_step`, `widS_keep`, `widS_init`, `widS_hinit`: the hypotheses of `run_eq_of_kernel`.
* `sflat_eq_widS`: `(SFlat P keyS scfg HybCfg.h11.knobs HybCfg.h11).run Y ρ =
  (WidS P keyS scfg κ).run Y ρ`.
* `step12S`: the ideal execution with `simS` is `A.liftRight` in front of
  `(SOuter P keyS scfg HybCfg.h11).comp (hashTable P)`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Sender.SimS

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.CorruptSender
  QromOT.BatchOT.CorruptSender.Proofs Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Sender
open QromOT.BatchOTq.Receiver.Sim (FQ FRep FLend FSpec callF noWires lift)

variable {P : Params}

/-! ### Free-monad helpers -/

/-! ### `fbatchOT`, corruption-routed with the sender corrupted, one call at a time -/

variable (P) in
/-- The ideal protocol of `fbatchOT` at `κ`, with the sender corrupted. -/
noncomputable abbrev FqS (κ : ℕ) :=
  ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol κ {0}

/-- A call of `fbatchOT`'s routed network port, classically, with the sender corrupted: the
corrupted sender's input reaches `inputStep`, the honest receiver's is refused; a backdoor query is
`backdoorStep`. -/
def fStepS : FQ P → BatchState P → FRep P × BatchState P
  | .inl (i, x), s =>
    if i = 0 then (.inl (inputStep i x s).1, (inputStep i x s).2) else (.inl none, s)
  | .inr q, s => (.inr (backdoorStep q s).1, (backdoorStep q s).2)

/-- **A call of the routed network port of `fbatchOT`**, sender corrupted, is `fStepS`. -/
theorem FR_handleS (κ : ℕ) (g : FQ P) (s : BatchState P) :
    (((FqS P κ).routeCorrupt {0}).handle (.inr g)).run s = pure (fStepS g s) := by
  rcases g with ⟨i, x⟩ | q
  · rcases fin_two_cases i with rfl | rfl
    · rw [QMachine.routeCorrupt_handle_inr_inl_of_mem _ _ (by decide)]
      rfl
    · rw [QMachine.routeCorrupt_handle_inr_inl_of_notMem _ _ (by decide)]
      rfl
  · rfl

/-- The inner machine of the closed ideal machine, as one simulator activation sees it. -/
noncomputable abbrev FBS (κ : ℕ) {L V : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V) :=
  ((FqS P κ).routeCorrupt {0}).below Empty ρ

/-- **A call of `fbatchOT` by the simulator** is one `fStepS`. -/
theorem runFrom_callFS (κ : ℕ) {L V β : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V) (g : FQ P)
    (k : FRep P → ProbOracleComp (QPorts (Empty ⊕ L) (FLend P) (FSpec P)) β) (s : BatchState P) :
    (FBS κ ρ).runFrom (lift (callF g >>= k)) s =
      (FBS κ ρ).runFrom (lift (k (fStepS g s).1)) (fStepS g s).2 := by
  have h : (FBS κ ρ).runFrom (lift (callF (V := Empty ⊕ L) g)) s = pure (fStepS g s) :=
    (Machine.runFrom_query (FBS κ ρ) _ s).trans (congrArg (ProbOracleComp.simulate _)
      (FR_handleS κ g s))
  refine (Machine.runFrom_bind (FBS κ ρ) (lift (callF g)) (fun a => lift (k a)) s).trans ?_
  exact (congrArg (· >>= _) h).trans (pure_bind _ _)

/-- **A private sample of the simulator** stays a private sample. -/
theorem runFrom_sampleS (κ : ℕ) {L V β γ : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V) (X : ProbComp γ)
    (k : γ → ProbOracleComp (QPorts (Empty ⊕ L) (FLend P) (FSpec P)) β) (s : BatchState P) :
    (FBS κ ρ).runFrom (lift (ProbOracleComp.sample X >>= k)) s =
      ProbOracleComp.sample X >>= fun x => (FBS κ ρ).runFrom (lift (k x)) s := by
  have h : (FBS κ ρ).runFrom
      (lift (ProbOracleComp.sample (spec := QPorts (Empty ⊕ L) (FLend P) (FSpec P)) X)) s =
        (fun a => (a, s)) <$> ProbOracleComp.sample X :=
    (congrArg (fun p => (FBS κ ρ).runFrom p s) (ProbOracleComp.simulate_sample _ X)).trans
      (Machine.runFrom_sample _ _ _)
  have hb : lift (ProbOracleComp.sample X >>= k) =
      lift (ProbOracleComp.sample X) >>= fun a => lift (k a) :=
    ProbOracleComp.simulate_bind _ _ _
  refine (congrArg (fun p => (FBS κ ρ).runFrom p s) hb).trans ?_
  refine (Machine.runFrom_bind (FBS κ ρ) (lift (ProbOracleComp.sample X)) (fun a => lift (k a))
    s).trans ?_
  exact (congrArg (· >>= _) h).trans (map_bind_eq_bind _ _ _)

/-! ### The network activations of the closed ideal machine, as samples -/

/-- The simulated receiver against `fbatchOT`, as a sample: the simulator's step and `fbatchOT`'s
new state. -/
noncomputable def idealRecv [Nonempty P.OutSeed] (scfg : SimConfig P) (s : SimState P)
    (F : BatchState P) (m : Flight P) : ProbComp ((NetR P × SimState P) × BatchState P) :=
  match s.phase, m with
  | .wait2, .f2 h => pure (simFlight3 s h, F)
  | .wait4 h, .f4 f4 =>
    if F.receiverChoice.isSome then do
      let r ← simDecideS scfg s h f4
      return (r, match r.1 with
        | some _ => F
        | none => (backdoorStep .abort F).2)
    else pure ((none, s), F)
  | .wait6 h f4, .f6 f6 =>
    match s.fin with
    | some fin =>
      pure ((none, { s with phase := .done h f4 }),
        (backdoorStep .deliver
          (inputStep 0 (.send (simPairs (s.T.out f6.1) fin.D fin.ystar fin.u f6.2)) F).2).2)
    | none => pure ((none, s), F)
  | _, _ => pure ((none, s), F)

/-- A classical network activation of the closed ideal machine, as a sample. -/
noncomputable def idealNet [Nonempty P.OutSeed] (scfg : SimConfig P) :
    NetQ P → SimState P → BatchState P →
      ProbComp ((RoutedNetR (OTOutput P.Output) (NetR P) × SimState P) × BatchState P)
  | .deliver i, s, F =>
    if i = 1 then
      match s.phase with
      | .start => pure ((.inr (simFlight1 s).1, (simFlight1 s).2), F)
      | _ =>
        match s.sOut with
        | some m => Prod.map (Prod.map .inr id) id <$> idealRecv scfg s F m
        | none => pure ((.inr none, s), F)
    else pure ((.inr none, s), F)
  | .read i, s, F => pure ((.inr (if i = 0 then s.sOut else s.out), s), F)
  | .inject i m, s, F =>
    if i = 0 then Prod.map (Prod.map .inr id) id <$> idealRecv scfg { s with sOut := some m } F m
    else pure ((.inr none, s), F)
  | .ro _, s, F => pure ((.inr none, s), F)

variable [Nonempty P.OutSeed]

/-- **The simulated receiver against `fbatchOT`** is the sample `idealRecv`. -/
theorem runFrom_simRecv (κ : ℕ) {L V : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V) (scfg : SimConfig P)
    (s : SimState P) (F : BatchState P) (m : Flight P) :
    (FBS κ ρ).runFrom (lift (simRecv (V := Empty ⊕ L) scfg s m)) F =
      ProbOracleComp.sample (idealRecv scfg s F m) := by
  obtain ⟨T, Hb, n, k, ρ', b, ab, ph, out, sOut, fin⟩ := s
  cases ph with
  | wait4 h =>
    cases m with
    | f4 f4 =>
      show (FBS κ ρ).runFrom (lift (simDecision _ _ h f4)) F = _
      rw [simDecision, runFrom_callFS]
      by_cases hc : F.receiverChoice.isSome = true
      · have hr : recvReady (fStepS (P := P) (.inr .query) F).1 = true := hc
        simp only [hr, ite_true]
        rw [runFrom_sampleS]
        simp only [idealRecv, hc, ite_true, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure]
        refine congrArg _ (funext fun r => ?_)
        rcases r with ⟨_ | f5, s'⟩
        · simp only
          rw [runFrom_callFS]
          rfl
        · rfl
      · have hr : recvReady (fStepS (P := P) (.inr .query) F).1 = false :=
          Bool.eq_false_iff.mpr hc
        have hc' : F.receiverChoice.isSome = false := Bool.eq_false_iff.mpr hc
        simp only [hr, Bool.false_eq_true, ite_false]
        simp only [idealRecv, hc', Bool.false_eq_true, ite_false, ProbOracleComp.sample_pure]
        rfl
    | _ => rfl
  | wait6 h f4 =>
    cases m with
    | f6 f6 =>
      cases fin with
      | none => rfl
      | some fin =>
        show (FBS κ ρ).runFrom (lift (simFlight6 (V := Empty ⊕ L)
          ⟨T, Hb, n, k, ρ', b, ab, .wait6 h f4, out, sOut, some fin⟩ h f4 f6)) F = _
        simp only [simFlight6]
        rw [runFrom_callFS, runFrom_callFS]
        rfl
    | _ => rfl
  | _ => cases m <;> rfl

/-- The simulated receiver, its reply on the routed network port, against `fbatchOT`. -/
theorem runFrom_map_simRecv (κ : ℕ) {L V : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V)
    (scfg : SimConfig P) (s : SimState P) (F : BatchState P) (m : Flight P) :
    (FBS κ ρ).runFrom (lift (Prod.map (Sum.inr (α := Option (OTOutput P.Output))) id <$>
        simRecv (V := Empty ⊕ L) scfg s m)) F =
      ProbOracleComp.sample (Prod.map (Prod.map .inr id) id <$> idealRecv scfg s F m) := by
  refine (congrArg (fun X => (FBS κ ρ).runFrom X F) (ProbOracleComp.simulate_map _ _ _)).trans ?_
  refine (Machine.runFrom_map _ _ _ _).trans ?_
  rw [runFrom_simRecv, ProbOracleComp.sample_map]
  rfl

/-- **`deliver i` of the simulator against `fbatchOT`** is the sample `idealNet`. -/
theorem runFrom_simNet_deliver (κ : ℕ) (scfg : SimConfig P) (i : Fin 2) {V : Type}
    (ρ : (Empty ⊕ Empty) ⊕ LN P (.deliver i) ↪ V) (s : SimState P) (F : BatchState P) :
    (FBS κ ρ).runFrom (lift (simNet scfg (.deliver i) s)) F =
      ProbOracleComp.sample (idealNet scfg (.deliver i) s F) := by
  rcases fin_two_cases i with rfl | rfl
  · rfl
  · obtain ⟨T, Hb, n, k, ρ', b, ab, ph, out, sOut, fin⟩ := s
    cases ph with
    | start => rfl
    | _ =>
      cases sOut with
      | none => rfl
      | some m => exact runFrom_map_simRecv κ ρ scfg _ F m

/-- **`read i` of the simulator against `fbatchOT`** is the sample `idealNet`. -/
theorem runFrom_simNet_read (κ : ℕ) (scfg : SimConfig P) (i : Fin 2) {V : Type}
    (ρ : (Empty ⊕ Empty) ⊕ LN P (.read i) ↪ V) (s : SimState P) (F : BatchState P) :
    (FBS κ ρ).runFrom (lift (simNet scfg (.read i) s)) F =
      ProbOracleComp.sample (idealNet scfg (.read i) s F) :=
  rfl

/-- **`inject i m` of the simulator against `fbatchOT`** is the sample `idealNet`. -/
theorem runFrom_simNet_inject (κ : ℕ) (scfg : SimConfig P) (i : Fin 2) (m : Flight P) {V : Type}
    (ρ : (Empty ⊕ Empty) ⊕ LN P (.inject i m) ↪ V) (s : SimState P) (F : BatchState P) :
    (FBS κ ρ).runFrom (lift (simNet scfg (.inject i m) s)) F =
      ProbOracleComp.sample (idealNet scfg (.inject i m) s F) := by
  rcases fin_two_cases i with rfl | rfl
  · exact runFrom_map_simRecv κ ρ scfg _ F m
  · rfl

/-! ### The closed ideal machine -/

variable [Nonempty P.Table] [Nonempty P.Seed]

variable (P) in
/-- `simS`, lifted past the party port. -/
noncomputable abbrev simLiftS (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) :=
  (simS P keyS scfg).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))

variable (P) in
/-- **The closed ideal machine**: `simS`, lifted past the party port, in front of the
corruption-routed `fbatchOT`. Its register is `Empty ⊕ Empty` and its interface is the routed one,
as hybrid 11's. -/
noncomputable def WidS (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) (κ : ℕ) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
  (simLiftS P keyS scfg).comp ((FqS P κ).routeCorrupt {0})

section Handle

variable (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) (κ : ℕ)

/-- A network activation of the closed ideal machine: the simulator against `fbatchOT`. -/
theorem widS_handle_net (q : NetQ P) (s : SimState P) (F : BatchState P) :
    ((WidS P keyS scfg κ).handle (.inr (.inr q))).run (s, F) =
      Equiv.prodAssoc _ _ _ <$>
        (FBS κ (Function.Embedding.refl _)).runFrom (lift (simNet scfg q s)) F :=
  QMachine.comp_handle_run_below _ _ _ _

/-- A party-port activation of the closed ideal machine: `fbatchOT`'s `inputStep` for the honest
receiver, refused for the corrupted sender. -/
theorem widS_handle_party (i : Fin 2) (x : BatchInput P) (s : SimState P) (F : BatchState P) :
    ((WidS P keyS scfg κ).handle (.inl (i, x))).run (s, F) =
      pure (if i = 0 then none else (inputStep i x F).1,
        (s, if i = 0 then F else (inputStep i x F).2)) := by
  rcases fin_two_cases i with rfl | rfl <;> rfl

/-- An adversary's party-port call on the routed network port is swallowed by `simS`. -/
theorem widS_handle_advParty (i : Fin 2) (x : BatchInput P) (s : SimState P) (F : BatchState P) :
    ((WidS P keyS scfg κ).handle (.inr (.inl (i, x)))).run (s, F) = pure (.inl none, (s, F)) :=
  rfl

end Handle

/-! ### Kernel steps with a deterministic kernel -/

section KStep

open QromOT.BatchOTq.Receiver.Bind (KStep KKeep)

variable {O ιE : Type} {LE E : ιE → Type}
  (M₁ M₂ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)

/-- **A classical activation**, deterministic kernel `g`: both activations are samples with
postprocessing, and the laws agree after `g`. -/
theorem kstepD_sample (g : M₂.State → M₁.State) (q : ιE) (s : M₂.State) {ρ₁ ρ₂ : Type}
    (F₁ : ρ₁ → E q × M₁.State) (F₂ : ρ₂ → E q × M₂.State) (p₁ : ProbComp ρ₁)
    (p₂ : ProbComp ρ₂)
    (h₁ : (M₁.handle q).run (g s) = F₁ <$> ProbOracleComp.sample p₁)
    (h₂ : (M₂.handle q).run s = F₂ <$> ProbOracleComp.sample p₂)
    (h : p₁.eval.map F₁ = p₂.eval.map fun x => ((F₂ x).1, g (F₂ x).2)) :
    KStep M₁ M₂ (fun s => PMF.pure (g s)) q s := by
  intro τ oracle t
  rw [PMF.pure_bind, h₁, h₂, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, PMF.map_comp, PMF.map_comp,
    PMF.bind_map]
  have hL : (Prod.map F₁ id ∘ fun x => (x, t)) = (fun y => (y, t)) ∘ F₁ := rfl
  rw [hL, ← PMF.map_comp, h, PMF.map_comp, ← PMF.bind_pure_comp]
  refine congrArg _ (funext fun x => ?_)
  show PMF.pure (((F₂ x).1, g (F₂ x).2), t) =
    PMF.map (fun s₁ => (((F₂ x).1, s₁), t)) (PMF.pure (g (F₂ x).2))
  exact (PMF.pure_map (fun s₁ => (((F₂ x).1, s₁), t)) (g (F₂ x).2)).symm

/-- **A returned value**, deterministic kernel `g`. -/
theorem kstepD_pure (g : M₂.State → M₁.State) (q : ιE) (s : M₂.State) (a : E q × M₁.State)
    (b : E q × M₂.State) (h₁ : (M₁.handle q).run (g s) = pure a)
    (h₂ : (M₂.handle q).run s = pure b) (h : a = (b.1, g b.2)) :
    KStep M₁ M₂ (fun s => PMF.pure (g s)) q s := by
  intro τ oracle t
  rw [PMF.pure_bind, h₁, h₂, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure,
    PMF.pure_bind, h]
  show PMF.pure ((b.1, g b.2), t) = PMF.map (fun s₁ => ((b.1, s₁), t)) (PMF.pure (g b.2))
  exact (PMF.pure_map (fun s₁ => ((b.1, s₁), t)) (g b.2)).symm

/-- **A device activation**, deterministic kernel `g`: both apply `op` and reply `r`. -/
theorem kstepD_query (g : M₂.State → M₁.State) (q : ιE) (s : M₂.State) (op : QOp (O ⊕ LE q))
    (r : E q)
    (h₁ : (M₁.handle q).run (g s) =
      (ProbOracleComp.query (spec := QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl op) >>= fun _ => pure (r, g s)))
    (h₂ : (M₂.handle q).run s =
      (ProbOracleComp.query (spec := QPorts (O ⊕ LE q) (fun _ : Empty => Empty) OracleSpec.empty)
        (.inl op) >>= fun _ => pure (r, s))) :
    KStep M₁ M₂ (fun s => PMF.pure (g s)) q s := by
  have hμ : (fun s => (PMF.pure ()).map fun _ : Unit => g s) = fun s => PMF.pure (g s) :=
    funext fun s => PMF.pure_map _ _
  rw [← hμ]
  intro τ oracle t
  exact Receiver.Bind.kstep_query M₁ M₂ (PMF.pure ()) (fun s _ => g s) q s op r (fun _ => h₁) h₂
    oracle t

/-- The invariant is kept by a classical activation whose program keeps it on its support. -/
theorem keepD_sample (Inv : M₂.State → Prop) (q : ιE) (s : M₂.State) {ρ₂ : Type}
    (F₂ : ρ₂ → E q × M₂.State) (p₂ : ProbComp ρ₂)
    (h₂ : (M₂.handle q).run s = F₂ <$> ProbOracleComp.sample p₂)
    (h : ∀ x ∈ p₂.eval.support, Inv (F₂ x).2) : KKeep M₂ Inv q s := by
  intro τ oracle t r s' t' hx
  rw [h₂, ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, PMF.map_comp,
    PMF.mem_support_map_iff] at hx
  obtain ⟨x, hx, hxe⟩ := hx
  have : s' = (F₂ x).2 := (congrArg (fun y => y.1.2) hxe).symm
  exact this ▸ h x hx

end KStep

/-! ### The kernel and the invariant -/

/-- The simulated receiver's phase is `done`. -/
def SPh.isDone : SPh P → Bool
  | .done _ _ => true
  | _ => false

/-- The simulated receiver's phase is `aborted`. -/
def SPh.isAborted : SPh P → Bool
  | .aborted _ _ => true
  | _ => false

/-- The simulated receiver's phase is `wait6`. -/
def SPh.isWait6 : SPh P → Bool
  | .wait6 _ _ => true
  | _ => false

/-- The receiver's phase of hybrid 11 for a phase of the simulator, with `fbatchOT`'s state `F`:
the labels at `wait6` are `0`, as `simDecide`'s; the output after flight 6 is the selection of the
sent pairs by the receiver's input. -/
def SPh.toR (F : BatchState P) : SPh P → RPhase P
  | .start => .start
  | .wait2 => .wait2
  | .wait4 h => .wait4 h
  | .wait6 _ _ => .wait6 0
  | .done _ _ => .done (select (F.senderMsgs.getD 0) (F.receiverChoice.getD 0))
  | .aborted _ _ => .aborted

open Classical in
/-- `flag₂` of hybrid 11 after the decision on the opening `f4`: `RankAt` with the simulator's `b`
and `ab`. -/
noncomputable def rankFlag (s : SimState P) (f4 : P.Flight4) : Bool :=
  match s.b, s.ab with
  | some b, some ab => decide (RankAt s.T s.ρ (fun i a => s.k (i, a)) b ab (some f4))
  | _, _ => false

open Classical in
/-- **The core of hybrid 11** for the simulator's state `s` and `fbatchOT`'s state `F`. The input
`σ` is `fbatchOT`'s; the ghosts are recomputed from the digest and the opening recorded in the
phase: the cut record `(h, none)` (the plain packet hash extracts nothing), the decision record
`(f4, Hb f4.1)`, `mark`, `flag₁` (raised at flight 3, re-raised at the decision) and `flag₂`. -/
noncomputable def coreOfSim (s : SimState P) (F : BatchState P) : Core P where
  T := s.T
  prog := match s.phase with
    | .start => true
    | _ => false
  vS := .off
  n := s.n
  b := s.b
  k := s.k
  K := none
  ρ := s.ρ
  ab := s.ab
  σ := F.receiverChoice
  phase := s.phase.toR F
  out := s.out
  sOut := s.sOut
  cut := match s.phase with
    | .start | .wait2 => none
    | .wait4 h | .wait6 h _ | .done h _ | .aborted h _ => some (h, none)
  dec := match s.phase with
    | .wait6 _ f4 | .done _ f4 | .aborted _ f4 => some (f4, s.Hb f4.1)
    | _ => none
  mark := match s.phase with
    | .wait6 h f4 | .done h f4 | .aborted h f4 =>
      decide (s.Hb f4.1 = h ∧ (none : Option P.Packet) ≠ some f4.1)
    | _ => false
  flag₁ := match s.phase with
    | .start | .wait2 => false
    | .wait4 _ =>
      decide (ZeroAt s.T s.ρ (fun i a => s.k (i, a)) none ∨
        SepAt s.T s.ρ (fun i a => s.k (i, a)) none)
    | _ =>
      decide (ZeroAt s.T s.ρ (fun i a => s.k (i, a)) none ∨
          SepAt s.T s.ρ (fun i a => s.k (i, a)) none) ||
        decide (ZeroAt s.T s.ρ (fun i a => s.k (i, a)) none ∨
          SepAt s.T s.ρ (fun i a => s.k (i, a)) none)
  flag₂ := match s.phase with
    | .wait6 _ f4 | .done _ f4 | .aborted _ f4 => rankFlag s f4
    | _ => false
  fin := s.fin

/-- **The kernel**: the state of hybrid 11 (flat) for a state of the closed ideal machine. -/
noncomputable def toH11 (x : SimState P × BatchState P) : Core P × P.BindTable :=
  (coreOfSim x.1 x.2, x.1.Hb)

/-- **The invariant** of the closed ideal machine: `fbatchOT` is aborted exactly when the simulated
receiver is, delivered and holding the sender's pairs exactly when it is done; at `wait6` and
`done` the receiver's input is present; at `wait6` the simulator's `fin` is set. -/
structure IInv (x : SimState P × BatchState P) : Prop where
  aborted : x.2.aborted = x.1.phase.isAborted
  delivered : x.2.delivered = x.1.phase.isDone
  msgs : x.2.senderMsgs.isSome = x.1.phase.isDone
  choice : x.1.phase.isWait6 = true ∨ x.1.phase.isDone = true → x.2.receiverChoice.isSome = true
  fin : x.1.phase.isWait6 = true → x.1.fin.isSome = true

omit [Nonempty P.OutSeed] [Nonempty P.Table] [Nonempty P.Seed] in
/-- The receiver's output on `query` agrees with `fbatchOT`'s, under the invariant. -/
theorem outputOf_toR (s : SimState P) (F : BatchState P) (hI : IInv (s, F)) :
    outputOf (s.phase.toR F) = F.receiverOutput := by
  obtain ⟨msgs, ch, del, abt⟩ := F
  obtain ⟨hA, hD, hM, hC, -⟩ := hI
  obtain ⟨T, Hb, n, k, ρ, b, ab, ph, out, sOut, fin⟩ := s
  dsimp only at hA hD hM hC
  cases ph with
  | done h f4 =>
    have hm : msgs.isSome = true := hM
    have hc : ch.isSome = true := hC (Or.inr rfl)
    obtain ⟨m, rfl⟩ := Option.isSome_iff_exists.mp hm
    obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.mp hc
    subst hA hD
    rfl
  | aborted h f4 =>
    subst hA
    rfl
  | _ =>
    subst hA hD
    rfl

/-! ### Hybrid 11 against the closed ideal machine, activation by activation -/

/-- A returned value, evaluated and mapped. -/
theorem eval_map_pure {α β : Type} (x : α) (f : α → β) :
    (pure x : ProbComp α).eval.map f = PMF.pure (f x) := by
  rw [ProbComp.eval_pure, PMF.pure_map]

/-- Two returned values, evaluated and mapped to the same value. -/
theorem eval_map_pure_eq {α β γ : Type} {x : α} {y : γ} {f : α → β} {g : γ → β} (p : ProbComp α)
    (q : ProbComp γ) (hp : p = pure x) (hq : q = pure y) (h : f x = g y) :
    p.eval.map f = q.eval.map g := by
  rw [hp, hq, eval_map_pure, eval_map_pure, h]

omit [Nonempty P.Seed] in
/-- **The receiver of hybrid 11 is the simulated receiver against `fbatchOT`**, under the
invariant: the receiver's step on the message `m`, with the answer of `hashTable` to its hash call,
has the law of `idealRecv` carried by the kernel. -/
theorem recv_eq (scfg : SimConfig P) (s : SimState P) (F : BatchState P) (m : Flight P)
    (hI : IInv (s, F)) :
    (recvStep scfg HybCfg.h11.knobs (coreOfSim s F) m
        (tableAns s.Hb (recvCall (coreOfSim s F) m))).eval.map (fun r => (r.1, (r.2, s.Hb))) =
      (idealRecv scfg s F m).eval.map fun x => (x.1.1, toH11 (x.1.2, x.2)) := by
  obtain ⟨msgs, ch, del, abt⟩ := F
  obtain ⟨hA, hD, hM, hC, hF⟩ := hI
  obtain ⟨T, Hb, n, k, ρ, b, ab, ph, out, sOut, fin⟩ := s
  dsimp only at hA hD hM hC hF
  cases ph with
  | wait4 h =>
    cases m with
    | f4 f4 =>
      cases ch with
      | none => exact eval_map_pure_eq _ _ rfl rfl rfl
      | some σ =>
        subst hD
        simp only [idealRecv, recvStep, recvCall, tableAns, coreOfSim, SPh.toR, decision,
          simDecideS, Option.isSome_some, ite_true, ProbComp.eval_bind, PMF.map_bind,
          PMF.bind_bind, ProbComp.eval_pure, PMF.pure_map, HybCfg.h11,
          HybCfg.knobs, simDecide]
        congr 1; funext b'; congr 1; funext ab'
        simp only [Core.sc, SimState.sc, Core.eS]
        by_cases hacc :
            simAccept T ⟨n, b', k, ρ, ab', 0⟩ false none (some h) (some f4) (Hb f4.1) = true
        · simp only [hacc, ite_true, ProbComp.eval_bind, PMF.map_bind, PMF.bind_bind,
            ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
          rfl
        · simp only [hacc, ite_false, Bool.false_eq_true, ProbComp.eval_pure, PMF.pure_bind,
            PMF.pure_map]
          rfl
    | _ => exact eval_map_pure_eq _ _ rfl rfl rfl
  | wait6 h f4 =>
    cases m with
    | f6 f6 =>
      obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.mp (hC (Or.inl rfl))
      obtain ⟨fn, rfl⟩ := Option.isSome_iff_exists.mp (hF rfl)
      cases msgs with
      | some _ => exact absurd hM (by simp [SPh.isDone])
      | none =>
        subst hA
        exact eval_map_pure_eq _ _ rfl rfl rfl
    | _ => exact eval_map_pure_eq _ _ rfl rfl rfl
  | _ => cases m <;> exact eval_map_pure_eq _ _ rfl rfl rfl

omit [Nonempty P.Seed] in
/-- `recv_eq`, with the reply routed to the network port. -/
theorem recv_eq_inr (scfg : SimConfig P) (s : SimState P) (F : BatchState P) (m : Flight P)
    (hI : IInv (s, F)) :
    (recvStep scfg HybCfg.h11.knobs (coreOfSim s F) m
        (tableAns s.Hb (recvCall (coreOfSim s F) m))).eval.map
        (fun r => ((Sum.inr r.1 : RoutedNetR (OTOutput P.Output) (NetR P)), (r.2, s.Hb))) =
      (Prod.map (Prod.map .inr id) id <$> idealRecv scfg s F m).eval.map
        fun x => (x.1.1, toH11 (x.1.2, x.2)) := by
  have h := congrArg (PMF.map fun y : NetR P × (Core P × P.BindTable) =>
    ((Sum.inr y.1 : RoutedNetR (OTOutput P.Output) (NetR P)), y.2)) (recv_eq scfg s F m hI)
  rw [PMF.map_comp, PMF.map_comp] at h
  rw [ProbComp.eval_map, PMF.map_comp]
  exact h

omit [Nonempty P.Seed] in
/-- **A classical network activation of hybrid 11 is one of the closed ideal machine**, under the
invariant, carried by the kernel. -/
theorem net_eq (scfg : SimConfig P) (q : NetQ P) (s : SimState P) (F : BatchState P)
    (hI : IInv (s, F)) :
    (netStepC scfg HybCfg.h11.knobs (coreOfSim s F) q
        (tableAns s.Hb (netCall (coreOfSim s F) q))).eval.map
        (fun r => ((Sum.inr r.1 : RoutedNetR (OTOutput P.Output) (NetR P)), (r.2, s.Hb))) =
      (idealNet scfg q s F).eval.map fun x => (x.1.1, toH11 (x.1.2, x.2)) := by
  cases q with
  | deliver i =>
    rcases fin_two_cases i with rfl | rfl
    · exact eval_map_pure_eq _ _ rfl rfl rfl
    · obtain ⟨T, Hb, n, k, ρ, b, ab, ph, out, sOut, fin⟩ := s
      cases ph with
      | start => exact eval_map_pure_eq _ _ rfl rfl rfl
      | _ =>
        cases sOut with
        | none => exact eval_map_pure_eq _ _ rfl rfl rfl
        | some m => exact recv_eq_inr scfg _ F m hI
  | read i => exact eval_map_pure_eq _ _ rfl rfl rfl
  | inject i m =>
    rcases fin_two_cases i with rfl | rfl
    · exact recv_eq_inr scfg { s with sOut := some m } F m
        ⟨hI.aborted, hI.delivered, hI.msgs, hI.choice, hI.fin⟩
    · exact eval_map_pure_eq _ _ rfl rfl rfl
  | ro g => exact eval_map_pure_eq _ _ rfl rfl rfl

/-! ### The invariant is kept -/

omit [Nonempty P.OutSeed] [Nonempty P.Table] [Nonempty P.Seed] in
/-- The invariant away from `wait6`, `done` and `aborted`: nothing aborted, delivered or sent. -/
theorem iinv_quiet (s : SimState P) (F : BatchState P) (hA : F.aborted = false)
    (hD : F.delivered = false) (hM : F.senderMsgs = none) (h6 : s.phase.isWait6 = false)
    (hd : s.phase.isDone = false) (ha : s.phase.isAborted = false) : IInv (s, F) where
  aborted := hA.trans ha.symm
  delivered := hD.trans hd.symm
  msgs := by rw [hM]; exact hd.symm
  choice h := by rw [h6, hd] at h; simp at h
  fin h := by rw [h6] at h; simp at h

omit [Nonempty P.Table] [Nonempty P.Seed] in
/-- The outcomes of the simulator's decision: flight 5 with `fin` set at `wait6`, or no reply at
`aborted`. -/
theorem simDecideS_support (scfg : SimConfig P) (s : SimState P) (h : P.Flight2) (f4 : P.Flight4)
    (r : NetR P × SimState P) (hr : r ∈ (simDecideS scfg s h f4).eval.support) :
    (r.1.isSome = true ∧ r.2.phase = .wait6 h f4 ∧ r.2.fin.isSome = true) ∨
      (r.1 = none ∧ r.2.phase = .aborted h f4) := by
  simp only [simDecideS, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hr
  obtain ⟨b, -, ab, -, hr⟩ := hr
  by_cases hc : simAccept s.T (s.sc b ab) false none (some h) (some f4) (s.Hb f4.1) = true
  · simp only [hc, ite_true, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨u, -, rfl⟩ := hr
    exact Or.inl ⟨rfl, rfl, rfl⟩
  · simp only [hc, Bool.false_eq_true, ite_false, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hr
    subst hr
    exact Or.inr ⟨rfl, rfl⟩

omit [Nonempty P.Table] [Nonempty P.Seed] in
/-- **`idealRecv` keeps the invariant.** -/
theorem idealRecv_inv (scfg : SimConfig P) (s : SimState P) (F : BatchState P) (m : Flight P)
    (hI : IInv (s, F)) (x : (NetR P × SimState P) × BatchState P)
    (hx : x ∈ (idealRecv scfg s F m).eval.support) : IInv (x.1.2, x.2) := by
  obtain ⟨msgs, ch, del, abt⟩ := F
  obtain ⟨T, Hb, n, k, ρ, b, ab, ph, out, sOut, fin⟩ := s
  have hpure : ∀ y : (NetR P × SimState P) × BatchState P,
      x ∈ (pure y : ProbComp _).eval.support → x = y := fun y h => by
    simpa only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] using h
  obtain ⟨hA, hD, hM, hC, hF⟩ := hI
  dsimp only at hA hD hM hC hF
  cases ph with
  | wait2 =>
    cases m with
    | f2 h =>
      obtain rfl := hpure _ hx
      cases msgs with
      | some _ => simp [SPh.isDone] at hM
      | none => exact iinv_quiet _ _ hA hD rfl rfl rfl rfl
    | _ => obtain rfl := hpure _ hx; exact ⟨hA, hD, hM, hC, hF⟩
  | wait4 h =>
    cases m with
    | f4 f4 =>
      cases ch with
      | none => obtain rfl := hpure _ hx; exact ⟨hA, hD, hM, hC, hF⟩
      | some σ =>
        cases msgs with
        | some _ => simp [SPh.isDone] at hM
        | none =>
          subst hA hD
          simp only [idealRecv, Option.isSome_some, ite_true, ProbComp.eval_bind,
            ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure,
            Set.mem_singleton_iff] at hx
          obtain ⟨⟨r1, r2⟩, hr, rfl⟩ := hx
          rcases simDecideS_support scfg _ h f4 _ hr with ⟨h1, hph, hfin⟩ | ⟨h1, hph⟩
          · obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.mp h1
            obtain ⟨T', Hb', n', k', ρ', b', ab', ph', out', sOut', fin'⟩ := r2
            dsimp only at hph hfin
            subst hph
            exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => hfin⟩
          · subst h1
            obtain ⟨T', Hb', n', k', ρ', b', ab', ph', out', sOut', fin'⟩ := r2
            dsimp only at hph
            subst hph
            exact ⟨rfl, rfl, rfl, fun h => by simp [SPh.isWait6, SPh.isDone] at h,
              fun h => by simp [SPh.isWait6] at h⟩
    | _ => obtain rfl := hpure _ hx; exact ⟨hA, hD, hM, hC, hF⟩
  | wait6 h f4 =>
    cases m with
    | f6 f6 =>
      obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.mp (hC (Or.inl rfl))
      obtain ⟨fn, rfl⟩ := Option.isSome_iff_exists.mp (hF rfl)
      cases msgs with
      | some _ => simp [SPh.isDone] at hM
      | none =>
        subst hA hD
        obtain rfl := hpure _ hx
        exact ⟨rfl, rfl, rfl, fun _ => rfl, fun h => by simp [SPh.isWait6] at h⟩
    | _ => obtain rfl := hpure _ hx; exact ⟨hA, hD, hM, hC, hF⟩
  | _ => cases m <;> (obtain rfl := hpure _ hx; exact ⟨hA, hD, hM, hC, hF⟩)

omit [Nonempty P.Table] [Nonempty P.Seed] in
/-- **`idealNet` keeps the invariant.** -/
theorem idealNet_inv (scfg : SimConfig P) (q : NetQ P) (s : SimState P) (F : BatchState P)
    (hI : IInv (s, F)) (x : (RoutedNetR (OTOutput P.Output) (NetR P) × SimState P) × BatchState P)
    (hx : x ∈ (idealNet scfg q s F).eval.support) : IInv (x.1.2, x.2) := by
  have hpure : ∀ y : (RoutedNetR (OTOutput P.Output) (NetR P) × SimState P) × BatchState P,
      x ∈ (pure y : ProbComp _).eval.support → x = y := fun y h => by
    simpa only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] using h
  have hrecv : ∀ (s' : SimState P) (m : Flight P), IInv (s', F) →
      x ∈ (Prod.map (Prod.map .inr id) id <$> idealRecv scfg s' F m).eval.support →
        IInv (x.1.2, x.2) := fun s' m hI' h => by
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact idealRecv_inv scfg s' F m hI' y hy
  cases q with
  | deliver i =>
    rcases fin_two_cases i with rfl | rfl
    · obtain rfl := hpure _ hx; exact hI
    · obtain ⟨T, Hb, n, k, ρ, b, ab, ph, out, sOut, fin⟩ := s
      cases ph with
      | start =>
        obtain rfl := hpure _ hx
        obtain ⟨hA, hD, hM, -, -⟩ := hI
        obtain ⟨msgs, ch, del, abt⟩ := F
        dsimp only at hA hD hM
        cases msgs with
        | some _ => simp [SPh.isDone] at hM
        | none => exact iinv_quiet _ _ hA hD rfl rfl rfl rfl
      | _ =>
        cases sOut with
        | none => obtain rfl := hpure _ hx; exact hI
        | some m => exact hrecv _ m hI hx
  | read i => obtain rfl := hpure _ hx; exact hI
  | inject i m =>
    rcases fin_two_cases i with rfl | rfl
    · exact hrecv { s with sOut := some m } m
        ⟨hI.aborted, hI.delivered, hI.msgs, hI.choice, hI.fin⟩ hx
    · obtain rfl := hpure _ hx; exact hI
  | ro g => obtain rfl := hpure _ hx; exact hI

/-! ### The kernel hypotheses -/

section Kernel

variable (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) (κ : ℕ)

open QromOT.BatchOTq.Receiver.Bind (KStep KKeep keep_pure keep_query)

variable (P) in
/-- Hybrid 11, flat: `(SFix h11.knobs h11).comp (hashTable P)`, written directly. -/
noncomputable abbrev H11 (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) :=
  SFlat P keyS scfg HybCfg.h11.knobs HybCfg.h11

/-- The reply and the next state of a classical network activation of hybrid 11. -/
noncomputable abbrev netOut (s : SimState P) (r : NetR P × Core P) :
    RoutedNetR (OTOutput P.Output) (NetR P) × (Core P × P.BindTable) :=
  (.inr r.1, (r.2, s.Hb))

/-- **A classical network activation** (`deliver`, `read`, `inject`): both machines sample, and the
laws agree after the kernel (`net_eq`). -/
theorem widS_step_net (nq : NetQ P) (s : SimState P) (F : BatchState P) (hI : IInv (s, F))
    (h₂ : ((WidS P keyS scfg κ).handle (.inr (.inr nq))).run (s, F) =
      Equiv.prodAssoc _ _ _ <$> ProbOracleComp.sample (idealNet scfg nq s F))
    (h₁ : ((H11 P keyS scfg).handle (.inr (.inr nq))).run (toH11 (s, F)) =
      netOut s <$> ProbOracleComp.sample (netStepC scfg HybCfg.h11.knobs (coreOfSim s F) nq
        (tableAns s.Hb (netCall (coreOfSim s F) nq)))) :
    KStep (H11 P keyS scfg) (WidS P keyS scfg κ) (fun x => PMF.pure (toH11 x)) (.inr (.inr nq))
      (s, F) :=
  kstepD_sample (H11 P keyS scfg) (WidS P keyS scfg κ) toH11 (.inr (.inr nq)) (s, F) (netOut s)
    (Equiv.prodAssoc _ _ _) _ (idealNet scfg nq s F) h₁ h₂ (net_eq scfg nq s F hI)

/-- **The step hypothesis**: every activation of hybrid 11 from the kernel's state is the closed
ideal machine's activation, carried by the kernel. -/
theorem widS_step (q : RIdx P) (x : SimState P × BatchState P) (hI : IInv x) :
    KStep (H11 P keyS scfg) (WidS P keyS scfg κ) (fun x => PMF.pure (toH11 x)) q x := by
  obtain ⟨s, F⟩ := x
  rcases q with ⟨i, y⟩ | ⟨i, y⟩ | nq
  · intro τ oracle t
    refine kstepD_pure (H11 P keyS scfg) (WidS P keyS scfg κ) toH11 (.inl (i, y)) (s, F) _ _ rfl
      (widS_handle_party keyS scfg κ i y s F) ?_ oracle t
    rcases fin_two_cases i with rfl | rfl
    · rfl
    · cases y with
      | choose σ =>
        obtain ⟨msgs, ch, del, abt⟩ := F
        cases ch with
        | some τ' => rfl
        | none =>
          obtain ⟨T, Hb, n, k, ρ, b, ab, ph, out, sOut, fin⟩ := s
          cases ph with
          | done h f4 => exact absurd (hI.choice (Or.inr rfl)) (by simp)
          | start => rfl
          | wait2 => rfl
          | wait4 h => rfl
          | wait6 h f4 => rfl
          | aborted h f4 => rfl
      | query => exact Prod.ext (outputOf_toR s F hI) rfl
      | send _ => rfl
  · intro τ oracle t
    exact kstepD_pure (H11 P keyS scfg) (WidS P keyS scfg κ) toH11 (.inr (.inl (i, y))) (s, F) _ _
      rfl (widS_handle_advParty keyS scfg κ i y s F) rfl oracle t
  · cases nq with
    | ro g =>
      intro τ oracle t
      cases g <;>
        exact kstepD_query (H11 P keyS scfg) (WidS P keyS scfg κ) toH11 _ (s, F) _ _ rfl rfl
          oracle t
    | deliver i =>
      exact widS_step_net keyS scfg κ _ s F hI
        ((widS_handle_net keyS scfg κ _ s F).trans
          (congrArg _ (runFrom_simNet_deliver κ scfg i _ s F))) rfl
    | read i =>
      exact widS_step_net keyS scfg κ _ s F hI
        ((widS_handle_net keyS scfg κ _ s F).trans
          (congrArg _ (runFrom_simNet_read κ scfg i _ s F))) rfl
    | inject i m =>
      exact widS_step_net keyS scfg κ _ s F hI
        ((widS_handle_net keyS scfg κ _ s F).trans
          (congrArg _ (runFrom_simNet_inject κ scfg i m _ s F))) rfl

/-- A classical network activation of the closed ideal machine keeps the invariant
(`idealNet_inv`). -/
theorem widS_keep_net (nq : NetQ P) (s : SimState P) (F : BatchState P) (hI : IInv (s, F))
    (h₂ : ((WidS P keyS scfg κ).handle (.inr (.inr nq))).run (s, F) =
      Equiv.prodAssoc _ _ _ <$> ProbOracleComp.sample (idealNet scfg nq s F)) :
    KKeep (WidS P keyS scfg κ) IInv (.inr (.inr nq)) (s, F) :=
  keepD_sample (WidS P keyS scfg κ) IInv (.inr (.inr nq)) (s, F) (Equiv.prodAssoc _ _ _)
    (idealNet scfg nq s F) h₂ (fun x hx => idealNet_inv scfg nq s F hI x hx)

/-- **The invariant hypothesis**: every activation of the closed ideal machine keeps `IInv`. -/
theorem widS_keep (q : RIdx P) (x : SimState P × BatchState P) (hI : IInv x) :
    KKeep (WidS P keyS scfg κ) IInv q x := by
  obtain ⟨s, F⟩ := x
  rcases q with ⟨i, y⟩ | ⟨i, y⟩ | nq
  · intro τ oracle t
    refine keep_pure (WidS P keyS scfg κ) IInv (.inl (i, y)) (s, F) _ _
      (widS_handle_party keyS scfg κ i y s F) ?_ oracle t
    rcases fin_two_cases i with rfl | rfl
    · exact hI
    · cases y with
      | choose σ =>
        obtain ⟨msgs, ch, del, abt⟩ := F
        cases ch with
        | some τ' => exact hI
        | none => exact ⟨hI.aborted, hI.delivered, hI.msgs, fun _ => rfl, hI.fin⟩
      | query => exact hI
      | send _ => exact hI
  · intro τ oracle t
    exact keep_pure (WidS P keyS scfg κ) IInv (.inr (.inl (i, y))) (s, F) _ _
      (widS_handle_advParty keyS scfg κ i y s F) hI oracle t
  · cases nq with
    | ro g =>
      intro τ oracle t
      cases g <;>
        exact keep_query (WidS P keyS scfg κ) IInv _ (s, F) _ _ rfl hI oracle t
    | deliver i =>
      exact widS_keep_net keyS scfg κ _ s F hI
        ((widS_handle_net keyS scfg κ _ s F).trans
          (congrArg _ (runFrom_simNet_deliver κ scfg i _ s F)))
    | read i =>
      exact widS_keep_net keyS scfg κ _ s F hI
        ((widS_handle_net keyS scfg κ _ s F).trans
          (congrArg _ (runFrom_simNet_read κ scfg i _ s F)))
    | inject i m =>
      exact widS_keep_net keyS scfg κ _ s F hI
        ((widS_handle_net keyS scfg κ _ s F).trans
          (congrArg _ (runFrom_simNet_inject κ scfg i m _ s F)))

end Kernel


/-! ### The initial laws, and the run -/

section Run

variable (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) (κ : ℕ)

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
/-- The initial core of hybrid 11: the cells not yet programmed, no refresh, honest keys, lazy
`b` and `ab`. -/
theorem coreOf_h11 (d : Draws P) :
    coreOf HybCfg.h11 d =
      { T := d.T₀, prog := true, vS := .off, n := d.n, b := none, k := d.k, K := none, ρ := d.ρ,
        ab := none, σ := none, phase := .start, out := none, sOut := none, cut := none,
        dec := none, mark := false, flag₁ := false, flag₂ := false, fin := none } :=
  rfl

/-- **The initial laws**: hybrid 11's is the closed ideal machine's, carried by the kernel. The
draws of hybrid 11 that it does not read (`v`, `b`, `K`, `ab`) drop out. -/
theorem widS_init :
    (H11 P keyS scfg).init.eval =
      (WidS P keyS scfg κ).init.eval.bind fun x => PMF.pure (toH11 x) := by
  show (H11 P keyS scfg).init.eval = ((((pure {} : ProbComp (BatchState P)) >>= fun sP =>
    (simS P keyS scfg).init >>= fun sA => pure (sA, sP)) :
      ProbComp (SimState P × BatchState P)).eval.bind
        (fun x : SimState P × BatchState P => PMF.pure (toH11 x)))
  simp only [H11, SFlat, initCore, drawAll, simS, simInit, coreOf_h11, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_apply, PMF.bind_const]
  rfl

/-- The invariant holds initially. -/
theorem widS_hinit : ∀ x ∈ (WidS P keyS scfg κ).init.eval.support, IInv x := by
  show ∀ x : SimState P × BatchState P, x ∈ ((((pure {} : ProbComp (BatchState P)) >>= fun sP =>
    (simS P keyS scfg).init >>= fun sA => pure (sA, sP)) :
      ProbComp (SimState P × BatchState P)).eval.support) → IInv x
  intro x hx
  simp only [simS, simInit, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hx
  obtain ⟨Hb, -, T, -, n, -, k, -, ρ, -, rfl⟩ := hx
  exact iinv_quiet _ _ rfl rfl rfl rfl rfl rfl

/-- **Hybrid 11 is the closed ideal machine**, for every program on the routed interface
(`QMachine.run_eq_of_kernel`, with the deterministic kernel `toH11` and the invariant `IInv`). -/
theorem sflat_eq_widS {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    {α : Type} (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (SFlat P keyS scfg HybCfg.h11.knobs HybCfg.h11).run Y ρ = (WidS P keyS scfg κ).run Y ρ :=
  QMachine.run_eq_of_kernel (H11 P keyS scfg) (WidS P keyS scfg κ) IInv
    (fun x => PMF.pure (toH11 x)) (fun q x hx => widS_step keyS scfg κ q x hx)
    (fun q x hx => widS_keep keyS scfg κ q x hx) (widS_init keyS scfg κ)
    (widS_hinit keyS scfg κ) Y ρ

end Run

/-! ### Step 12 -/

variable (P) in
/-- **Step 12: the ideal execution is the adversary in front of hybrid 11.** With the sender
corrupted, the ideal execution of `fbatchOT` with the adversary `A` in front of `simS P keyS scfg`
is `A`, lifted past the party port, in front of `(SOuter h11).comp (hashTable P)`, for every
environment program `Z` and every state `ρ` of its wires. -/
theorem step12S (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) {AdvQ AdvR : Type}
    {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {β : Type}
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (idealAdv A (fun _ => simS P keyS scfg)) κ {0}).run Z ρ =
      (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((SOuter P keyS scfg HybCfg.h11).comp (hashTable P))).run Z ρ := by
  have h1 :
      qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (idealAdv A (fun _ => simS P keyS scfg)) κ {0} =
      (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (simLiftS P keyS scfg)).comp ((FqS P κ).routeCorrupt {0}) := by
    simp only [qExecMachine, idealAdv]
    rw [QMachine.liftRight_comp]
  refine (congrArg (fun M => QMachine.run M Z ρ) h1).trans ?_
  refine (QMachine.run_comp_assoc _ _ _ Z ρ).trans ?_
  exact QMachine.run_comp_congr _ (fun Y σ => (sflat_eq_widS keyS scfg κ Y σ).symm.trans
    (SOuter_comp_hashTable_run keyS scfg HybCfg.h11 Y σ).symm) Z ρ

end QromOT.BatchOTq.Sender.SimS
