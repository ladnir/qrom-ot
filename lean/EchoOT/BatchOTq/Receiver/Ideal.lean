module

public import EchoOT.BatchOTq.Receiver.Sim

/-!
# Step 8: the hidden world is the ideal execution

With the receiver corrupted, the ideal execution of `fbatchOT` with the adversary `A` in front of
the simulator `simR P R` (`Receiver/Sim.lean`) is `A`, lifted past the party port, in front of the
hidden world `Hidden.Whid P R`. The proof has two parts.

1. The ideal execution is `A.liftRight` in front of one closed machine `Wid P R κ`, the simulator
   lifted past the party port composed with the corruption-routed `fbatchOT`: `liftRight_comp`
   and `run_comp_assoc`, as `exec_eq_W₀` does on the real side.
2. `Wid P R κ` and `Whid P R` give every program on the routed interface the same law: two exact
   steps by `QMachine.run_eq_of_map` through `Whid1 P R`, the hidden world with its two (equal)
   tables merged into one.
   * `whid1_run`: the map `(k, T) ↦ ⟨k, T, T⟩` from `Whid1` to `Whid` (`flatStep_one`).
   * `wid_run`: the map `gOf (k, T) = (simOf k T, fOf k)` from `Whid1` to `Wid`. `fbatchOT`'s state
     `fOf k` holds the sender's input `k.msgs`, the choice `chosen k.r f5` and `delivered` once the
     hidden sender sent flight 6 for `f5`, and is never aborted. The map is total: every
     activation corresponds from every state, with no invariant.

Each `fbatchOT` call of the simulator is one classical step (`fStep`, `runFrom_callF`); the
simulated sender against `fbatchOT` is the hidden sender (`runFrom_simSend`). In particular:

* the backdoor `query` reports `senderReady = k.msgs.isSome`, so `simR` stalls on flight 5 exactly
  where `Whid`'s sender does;
* at the flight 5 that `Whid`'s sender acts on, `fbatchOT` holds no choice yet, so `choose σ̂` is
  effective, `deliver` releases, and the receiver's `query` returns `select msgs σ̂`;
* the honest sender's party input `(0, send msgs)` goes to `fbatchOT`'s `inputStep`, which replies
  `none` and stores `msgs` write-once, as `Whid`'s `hInput` does;
* the adversary's party-port calls for a party (`.inl (i, x)` on the routed network port) are
  answered `.inl none` by `simR` without reaching `fbatchOT`, as by `Whid`.

## Main definitions

* `Fq`, `fStep`: `fbatchOT`'s ideal protocol at `κ` with `{1}` corrupted, and one call of its routed
  network port.
* `fOf`, `gOf`: the correspondence of states.
* `Wid`: the closed ideal machine. `Whid1`: the hidden world with one table.

## Main results

* `runFrom_callF`, `runFrom_simSend`: the simulator's calls of `fbatchOT`, and its sender.
* `whid1_run`, `wid_run`, `wid_eq_whid`: `(Wid P R κ).run Y ρ = (Whid P R).run Y ρ` for every
  program `Y` on the routed interface.
* `step8`: `(qExecMachine (fbatchOT P).toQ.toQProtocol (idealAdv A (simR P R)) κ {1}).run Z ρ =
  (((A κ {1}).liftRight …).comp (Whid P R)).run Z ρ`.
* `receiverCase_of_whid`: `ReceiverCase P encS keyS (simR P R) ε` from the same bound against
  `A.liftRight` in front of `Whid P R`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.Sim

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq.Receiver.Hidden
open EchoOT.BatchOTq.Receiver.SaltFlat (RQ flatStep_one)

variable {P : Params} {R : RowsPart P}

/-! ### `fbatchOT`, corruption-routed, one call at a time -/

variable (P) in
/-- The ideal protocol of `fbatchOT` at `κ`, with the receiver corrupted. -/
noncomputable abbrev Fq (κ : ℕ) :=
  ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol κ {1}

/-- A call of `fbatchOT`'s routed network port, classically: the corrupted receiver's input reaches
`inputStep`, the honest sender's is refused; a backdoor query is `backdoorStep`. -/
def fStep : FQ P → BatchState P → FRep P × BatchState P
  | .inl (i, x), s =>
    if i = 1 then (.inl (inputStep i x s).1, (inputStep i x s).2) else (.inl none, s)
  | .inr q, s => (.inr (backdoorStep q s).1, (backdoorStep q s).2)

/-- A party input to `fbatchOT`'s ideal protocol is `inputStep`. -/
theorem Fq_handle_inl (κ : ℕ) (i : Fin 2) (x : BatchInput P) (s : BatchState P) :
    ((Fq P κ).handle (.inl (i, x))).run s = pure (inputStep i x s) :=
  rfl

/-- A backdoor query to `fbatchOT`'s ideal protocol is `backdoorStep`. -/
theorem Fq_handle_inr (κ : ℕ) (q : OTBackdoor) (s : BatchState P) :
    ((Fq P κ).handle (.inr q)).run s = pure (backdoorStep q s) :=
  rfl

/-- **A call of the routed network port of `fbatchOT`** is `fStep`. -/
theorem FR_handle (κ : ℕ) (g : FQ P) (s : BatchState P) :
    (((Fq P κ).routeCorrupt {1}).handle (.inr g)).run s = pure (fStep g s) := by
  rcases g with ⟨i, x⟩ | q
  · rcases fin_two_cases i with rfl | rfl
    · rw [QMachine.routeCorrupt_handle_inr_inl_of_notMem _ _ (by decide)]
      rfl
    · rw [QMachine.routeCorrupt_handle_inr_inl_of_mem _ _ (by decide)]
      rfl
  · rfl

/-- The inner machine of the closed ideal machine, as one simulator activation sees it. -/
noncomputable abbrev FB (κ : ℕ) {L V : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V) :=
  ((Fq P κ).routeCorrupt {1}).below Empty ρ

/-- A simulator activation lifted past the party port, as the closed ideal machine runs it. -/
noncomputable abbrev lift {V β : Type}
    (X : ProbOracleComp (QPorts V (FLend P) (FSpec P)) β) :=
  ProbOracleComp.simulate
    (liftImports (V := V) (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))) X

/-- **A call of `fbatchOT` by the simulator** is one `fStep`. -/
theorem runFrom_callF (κ : ℕ) {L V β : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V) (g : FQ P)
    (k : FRep P → ProbOracleComp (QPorts (Empty ⊕ L) (FLend P) (FSpec P)) β) (s : BatchState P) :
    (FB κ ρ).runFrom (lift (callF g >>= k)) s =
      (FB κ ρ).runFrom (lift (k (fStep g s).1)) (fStep g s).2 := by
  have h : (FB κ ρ).runFrom (lift (callF (V := Empty ⊕ L) g)) s = pure (fStep g s) :=
    (Machine.runFrom_query (FB κ ρ) _ s).trans (congrArg (ProbOracleComp.simulate _)
      (FR_handle κ g s))
  refine (Machine.runFrom_bind (FB κ ρ) (lift (callF g)) (fun a => lift (k a)) s).trans ?_
  exact (congrArg (· >>= _) h).trans (pure_bind _ _)

/-! ### The correspondence of states -/

/-- The choice that `fbatchOT` holds in a phase of the hidden world: `chosen r f5` once flight 6
was sent for `f5`, none before. -/
def chOf (r : P.Row → P.L) : HPhase P → Option P.Choice
  | .done f5 _ => some (chosen r f5)
  | _ => none

/-- `fbatchOT`'s state for a state `k` of the hidden core: the sender's input, the choice once
flight 6 was sent, delivered once flight 6 was sent, never aborted. -/
def fOf (k : HState P R (HX P)) : BatchState P :=
  ⟨k.msgs, chOf k.r k.phase, k.phase.isDone, false⟩

/-- **The simulated sender against `fbatchOT` is the hidden sender.** -/
theorem runFrom_simSend (κ : ℕ) {L V : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V)
    (k : HState P R (HX P)) (T : P.Table) (m : Flight P) :
    (FB κ ρ).runFrom (lift (simSend (V := Empty ⊕ L) (simOf k T) m)) (fOf k) =
      pure (((hSend (hidF P) T k m).1, simOf (hSend (hidF P) T k m).2 T),
        fOf (hSend (hidF P) T k m).2) := by
  obtain ⟨r, η, ξ, ζ, x, msgs, ph, out, Hb, h, rOut⟩ := k
  cases ph with
  | wait1 => cases m <;> rfl
  | wait3 f1 => cases m <;> rfl
  | wait5 =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none =>
        show (FB κ ρ).runFrom (lift (simF5 _ f5)) _ = _
        rw [simF5, runFrom_callF]
        rfl
      | some msgs =>
        have e : hSend (hidF P) T ⟨r, η, ξ, ζ, x, some msgs, .wait5, out, Hb, h, rOut⟩
            (.f5 f5) = (some (.f6 (ζ, simF6 r ζ T f5 x.2 (select msgs (chosen r f5)))),
              ⟨r, η, ξ, ζ, x, some msgs, .done f5 msgs,
                some (.f6 (ζ, simF6 r ζ T f5 x.2 (select msgs (chosen r f5)))), Hb, h, rOut⟩) := by
          rw [simF6_select]
          rfl
        rw [e]
        show (FB κ ρ).runFrom (lift (simF5 _ f5)) _ = _
        rw [simF5, runFrom_callF]
        rw [ite_eq_left (show ready (fStep (P := P) (.inr .query) (fOf ⟨r, η, ξ, ζ, x, some msgs,
          .wait5, out, Hb, h, rOut⟩)).1 = true from rfl)]
        rw [runFrom_callF, runFrom_callF, runFrom_callF]
        rfl
    | _ => rfl
  | done f5 msgs' => cases m <;> rfl

/-- **A simulated sender step**, with its reply on the routed network port, against `fbatchOT`. -/
theorem runFrom_lift_map_simSend (κ : ℕ) {L V : Type} (ρ : (Empty ⊕ Empty) ⊕ L ↪ V)
    (k : HState P R (HX P)) (T : P.Table) (m : Flight P) :
    (FB κ ρ).runFrom (lift (Prod.map (Sum.inr (α := Option (OTOutput P.Output))) id <$>
        simSend (V := Empty ⊕ L) (simOf k T) m)) (fOf k) =
      pure (((.inr (hSend (hidF P) T k m).1, simOf (hSend (hidF P) T k m).2 T),
        fOf (hSend (hidF P) T k m).2)) := by
  refine (congrArg (fun X => (FB κ ρ).runFrom X (fOf k))
    (ProbOracleComp.simulate_map _ _ _)).trans ?_
  refine (Machine.runFrom_map _ _ _ _).trans ?_
  rw [runFrom_simSend]
  rfl

/-- The state of the closed ideal machine for a state `(k, T)` of the hidden world with one table:
the simulator's copy `simOf k T` and `fbatchOT`'s state `fOf k`. -/
def gOf (s : HState P R (HX P) × P.Table) : SimState P R × BatchState P :=
  (simOf s.1 s.2, fOf s.1)

/-! ### The closed ideal machine -/

variable [Nonempty P.Table] [Nonempty P.Salt] [Nonempty P.OutSalt]

variable (P R) in
/-- `simR`, lifted past the party port. -/
noncomputable abbrev simLift (κ : ℕ) :=
  (simR P R κ).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))

variable (P R) in
/-- **The closed ideal machine**: `simR`, lifted past the party port, in front of the
corruption-routed `fbatchOT`. Its register is `Empty ⊕ Empty` and its interface is the routed one,
as `W₀`'s and `Whid`'s. -/
noncomputable def Wid (κ : ℕ) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
  (simLift P R κ).comp ((Fq P κ).routeCorrupt {1})

/-! ### The hidden world with one table -/

/-- A classical activation of the hidden world, with its one main table. -/
def step1 (q : RQ P) (s : HState P R (HX P) × P.Table) :
    RSpec P q × (HState P R (HX P) × P.Table) :=
  ((hStep (hidF P) q s.2 s.1).1, ((hStep (hidF P) q s.2 s.1).2, s.2))

/-- A network activation of the hidden world, with its one main table. -/
noncomputable def net1 : (q : NetQ P) → HState P R (HX P) × P.Table →
    ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ LN P q) (fun _ : Empty => Empty) OracleSpec.empty)
      (RoutedNetR (OTOutput P.Output) (NetR P) × (HState P R (HX P) × P.Table))
  | .ro .mainQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .mainQuery)) (fun _ : Empty => Empty)
        OracleSpec.empty) (.inl (mainGateOp P s.2 Function.Embedding.inr))
    return (.inr none, s)
  | .ro .bindQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .bindQuery)) (fun _ : Empty => Empty)
        OracleSpec.empty) (.inl (bindGateOp P s.1.Hb Function.Embedding.inr))
    return (.inr none, s)
  | .deliver i, s => pure (step1 (.inr (.inr (.deliver i))) s)
  | .read i, s => pure (step1 (.inr (.inr (.read i))) s)
  | .inject i m, s => pure (step1 (.inr (.inr (.inject i m))) s)

variable (P R) in
/-- **The hidden world with one table**: `Whid` with its two equal tables merged. -/
noncomputable def Whid1 :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) where
  State := HState P R (HX P) × P.Table
  init := do
    let k ← kInitH P R
    let T ← ProbComp.uniform P.Table
    return (k, T)
  handle
    | .inl x => fun s => pure (step1 (.inl x) s)
    | .inr (.inl x) => fun s => pure (step1 (.inr (.inl x)) s)
    | .inr (.inr q) => fun s => net1 q s

section Run

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **`Whid` is the hidden world with one table.** -/
theorem whid1_run (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) : (Whid1 P R).run Y ρ = (Whid P R).run Y ρ := by
  refine QMachine.run_eq_of_map (Whid1 P R) (Whid P R) (fun s => ⟨s.1, s.2, s.2⟩) ?_ ?_ Y ρ
  · show (SaltFlat.initOne (kInitH P R)).eval = _
    simp only [Whid1, SaltFlat.initOne, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      PMF.bind_bind, PMF.pure_bind]
    rfl
  · rintro (x | x | q) ⟨k, T⟩
    · show _ = pure (SaltFlat.flatStep (Chid P R) _ ⟨k, T, T⟩)
      rw [flatStep_one]
      rfl
    · show _ = pure (SaltFlat.flatStep (Chid P R) _ ⟨k, T, T⟩)
      rw [flatStep_one]
      rfl
    · cases q with
      | deliver i =>
        show _ = pure (SaltFlat.flatStep (Chid P R) _ ⟨k, T, T⟩)
        rw [flatStep_one]
        rfl
      | read i =>
        show _ = pure (SaltFlat.flatStep (Chid P R) _ ⟨k, T, T⟩)
        rw [flatStep_one]
        rfl
      | inject i m =>
        show _ = pure (SaltFlat.flatStep (Chid P R) _ ⟨k, T, T⟩)
        rw [flatStep_one]
        rfl
      | ro c => cases c <;> rfl

variable (P R) in
/-- **Step 8, closed form**: the hidden world with one table is the closed ideal machine. -/
theorem wid_run (κ : ℕ) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) : (Whid1 P R).run Y ρ = (Wid P R κ).run Y ρ := by
  refine QMachine.run_eq_of_map (Whid1 P R) (Wid P R κ) gOf ?_ ?_ Y ρ
  · show ((pure {} : ProbComp (BatchState P)) >>= fun sP =>
        (simR P R κ).init >>= fun sA => pure (sA, sP)).eval = _
    simp only [simR, Whid1, kInitH, kInit, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
      PMF.bind_bind, PMF.pure_bind]
    rfl
  · rintro (⟨i, x⟩ | x | q) ⟨k, T⟩
    · obtain ⟨r, η, ξ, ζ, x', msgs, ph, out, Hb, h, rOut⟩ := k
      rcases fin_two_cases i with rfl | rfl
      · cases x <;> cases msgs <;> rfl
      · rfl
    · rfl
    · obtain ⟨r, η, ξ, ζ, x', msgs, ph, out, Hb, h, rOut⟩ := k
      cases q with
      | deliver i =>
        rcases fin_two_cases i with rfl | rfl
        · cases rOut with
          | none => rfl
          | some m =>
            refine Eq.trans ?_ (QMachine.comp_handle_run_below (simLift P R κ)
                ((Fq P κ).routeCorrupt {1}) _ _).symm
            exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·) (runFrom_lift_map_simSend κ _
              ⟨r, η, ξ, ζ, x', msgs, ph, out, Hb, h, some m⟩ T m)).symm
        · rfl
      | read i => rfl
      | inject i m =>
        rcases fin_two_cases i with rfl | rfl
        · rfl
        · refine Eq.trans ?_ (QMachine.comp_handle_run_below (simLift P R κ)
            ((Fq P κ).routeCorrupt {1}) _ _).symm
          exact (congrArg (Equiv.prodAssoc _ _ _ <$> ·) (runFrom_lift_map_simSend κ _
            ⟨r, η, ξ, ζ, x', msgs, ph, out, Hb, h, some m⟩ T m)).symm
      | ro c => cases c <;> rfl

variable (P R) in
/-- **The closed ideal machine is the hidden world**, for every program on the routed interface. -/
theorem wid_eq_whid (κ : ℕ) (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) : (Wid P R κ).run Y ρ = (Whid P R).run Y ρ :=
  (wid_run P R κ Y ρ).symm.trans (whid1_run Y ρ)

end Run

/-! ### Step 8 -/

variable (P R) in
/-- **Step 8: the ideal execution is the adversary in front of the hidden world.** With the
receiver corrupted, the ideal execution of `fbatchOT` with the adversary `A` in front of `simR P R`
is `A`, lifted past the party port, in front of `Whid P R`, for every environment program `Z` and
every state `ρ` of its wires. -/
theorem step8 {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {β : Type}
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (idealAdv A (simR P R)) κ {1}).run Z ρ =
      (((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (Whid P R)).run Z ρ := by
  have h1 : qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P)
      (LB := fun _ _ => Empty)).toQProtocol
      (idealAdv A (simR P R)) κ {1} =
      (((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (simLift P R κ)).comp ((Fq P κ).routeCorrupt {1}) := by
    simp only [qExecMachine, idealAdv]
    rw [QMachine.liftRight_comp]
  refine (congrArg (fun M => QMachine.run M Z ρ) h1).trans ?_
  refine (QMachine.run_comp_assoc _ _ _ Z ρ).trans ?_
  exact QMachine.run_comp_congr _ (fun Y σ => wid_eq_whid P R κ Y σ) Z ρ

variable [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Offset]

variable (P R) in
/-- **The corrupt-receiver case from the hidden world**: if the real execution and `A`, lifted past
the party port, in front of `Whid P R` differ by at most `ε Qm Qb`, then `ReceiverCase` holds for
the simulator `simR P R`. -/
theorem receiverCase_of_whid (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (ε : ℕ → ℕ → ℝ)
    (h : ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
      (WZ : Type) [Wires WZ] (Ref : Type) [Fintype Ref] [DecidableEq Ref] (α : Type)
      (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
        (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
      (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) (Qm Qb : ℕ),
      OracleComp.IsCostBounded (portCost (mainCost P))
        ((((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
          WZ).link Z) Qm →
      OracleComp.IsCostBounded (portCost (bindCost P))
        ((((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
          WZ).link Z) Qb →
      |(((qExecMachine (batchOT P encS keyS) A κ {1}).run Z ρ).toOuterMeasure S).toReal -
        (((((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          (Whid P R)).run Z ρ).toOuterMeasure S).toReal| ≤ ε Qm Qb) :
    ReceiverCase P encS keyS (simR P R) ε := by
  intro AdvQ AdvR LAdv A κ WZ _ Ref _ _ α Z ρ S Qm Qb hm hb
  rw [step8 P R A κ Z ρ]
  exact h AdvQ AdvR LAdv A κ WZ Ref α Z ρ S Qm Qb hm hb

end EchoOT.BatchOTq.Receiver.Sim
