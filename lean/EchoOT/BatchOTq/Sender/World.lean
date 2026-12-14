module

public import EchoOT.BatchOTq.Receiver.World

/-!
# The flat real world `W₀S` of the corrupt-sender case, and step 0

`W₀S P keyS` is one machine, written directly, for the real execution with the sender corrupted,
`((π P encS keyS κ {0}).routeCorrupt {0}).comp (ro P)`: the honest receiver with its coins, the
tables `T` and `Hb`, and the one field of the corrupted sender that `π` keeps, its last injected
flight `sOut`. Its register type is that of the composite, `Empty ⊕ Empty`, and its interface is
the routed one (`RLend P`, `RSpec P` of `Receiver/World.lean`).

* Party port: `(1, x)` is the receiver's input; `(0, x)` is refused (`routeCorrupt`).
* Adversary inputs for a party, `.inr (.inl (i, x))`: ignored by `π` for the corrupted `i = 0`
  and refused for `i = 1` (`routeCorrupt`); the reply is `.inl none` either way.
* `deliver 1`: in phase `start`, the receiver's flight 1; otherwise the receiver processes `sOut`,
  if any. `deliver 0`: ignored.
* `read 0`: `sOut`; `read 1`: the receiver's last flight.
* `inject 0 m`: `sOut := m`, and the receiver processes `m`. `inject 1 m`: ignored.
* `ro mainQuery`, `ro bindQuery`: the XOR gates of `mainFun P T` and `bindFun P Hb` on the lent
  wires, at `Function.Embedding.inr` in `(Empty ⊕ Empty) ⊕ LN`.

The sender's coins and the rest of its state are not kept: the corrupted sender never acts in `π`.
So `W₀S` does not take `encS`.

## Main results

* `runFrom_receiverStartQ`, `runFrom_receiverOnQ`: against a machine that answers the reads from
  `T` and `Hb`, the receiver's reading steps are `receiverStart T` and `receiverOn T Hb`; twins of
  `runFrom_senderOnQ`.
* `step0S`: `(((π P encS keyS κ {0}).routeCorrupt {0}).comp (ro P)).run Y ρ = (W₀S P keyS).run Y ρ`,
  by `QMachine.run_eq_of_map` with the state map `w0sOf`.
* `exec_eq_W₀S`: the real execution with the sender corrupted is the adversary, lifted past the
  party port, in front of `W₀S`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Sender

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

/-! ### The receiver's reading steps -/

section Reading

variable [Nonempty P.Table] {V : Type} {ιI : Type} {I : ιI → Type} {M : Machine I (ROPorts P V)}
  {T : P.Table} {Hb : P.BindTable} {st : M.State}

omit [Nonempty P.Table] in
/-- Running a program that returns by cases on an option. -/
private theorem runFrom_option_pure {α β : Type} (x : Option α) (A : α → β) (B : β) :
    M.runFrom (match x with | some a => pure (A a) | none => pure B) st =
      pure (match x with | some a => A a | none => B, st) := by
  cases x <;> rfl

/-- **The receiver's first flight, reading the oracle, is `receiverStart`**, against a machine that
answers the reads from `T` and `Hb`. -/
theorem runFrom_receiverStartQ (h : AnswersReads M T Hb st) (s : RState P) :
    M.runFrom (receiverStartQ s) st = pure (receiverStart T s, st) := by
  obtain ⟨c, σ, ph, out⟩ := s
  cases ph with
  | start =>
    simp only [receiverStartQ, receiverStart, Machine.runFrom_bind,
      runFrom_readEval h _ _ _ _ (fun _ h₁ => flight1Reads₂_congr c h₁)
        (fun _ h₁ h₂ => flight1_congr c h₁ h₂),
      pure_bind, Machine.runFrom_pure]
  | _ => rfl

/-- **The receiver's reading step is `receiverOn`**, against a machine that answers the reads from
`T` and `Hb`. -/
theorem runFrom_receiverOnQ (h : AnswersReads M T Hb st) (s : RState P) (m : Flight P) :
    M.runFrom (receiverOnQ s m) st = pure (receiverOn T Hb s m, st) := by
  obtain ⟨c, σ, ph, out⟩ := s
  cases ph with
  | wait2 =>
    cases m with
    | f2 hd => rfl
    | _ => rfl
  | wait4 hd =>
    cases m with
    | f4 f4 =>
      cases σ with
      | none => rfl
      | some σ =>
        simp only [receiverOnQ, receiverOn, Machine.runFrom_bind, runFrom_readBind h, pure_bind,
          runFrom_readEval h _ _ _ _ (fun _ h₁ => flight4Reads₂_congr c f4 h₁)
            (fun _ h₁ h₂ => onFlight4_congr c Hb hd f4 h₁ h₂)]
        rw [onFlight4_congr (T := T) (T' := T) c Hb hd f4 (fun _ _ => rfl) (fun _ _ => rfl)]
        cases Receiver.onFlight4 T Hb c (some hd) (some f4) with
        | none => simp only [Machine.runFrom_pure]
        | some lab =>
          dsimp only
          cases Receiver.flight5 c σ (some lab) <;> rfl
    | _ => rfl
  | wait6 lab =>
    cases m with
    | f6 f6 =>
      cases σ with
      | none => rfl
      | some σ =>
        simp only [receiverOnQ, receiverOn, Machine.runFrom_bind,
          runFrom_readEval h dfltTable (outputReads c σ lab f6) (fun _ => ∅)
            (fun T => Receiver.output T c σ (some lab) (some f6)) (fun _ _ => rfl)
            (fun _ h₁ _ => output_congr c σ lab f6 h₁),
          pure_bind]
        cases Receiver.output T c σ (some lab) (some f6) <;> rfl
    | _ => rfl
  | start => cases m <;> rfl
  | done o => cases m <;> rfl
  | aborted => cases m <;> rfl

end Reading

/-! ### The flat world -/

variable (P) in
/-- The state of `W₀S`: the receiver's state, the tables, and the corrupted sender's last flight. -/
structure W0SState : Type where
  /-- The honest receiver, with its coins. -/
  rcv : RState P
  /-- The main table. -/
  T : P.Table
  /-- The packet hash. -/
  Hb : P.BindTable
  /-- The corrupted sender's last injected flight. -/
  sOut : Option (Flight P)

/-- The receiver processes `m`, in `W₀S`. -/
def W0SState.recv (s : W0SState P) (m : Flight P) : NetR P × W0SState P :=
  let r := receiverOn s.T s.Hb s.rcv m
  (r.1, { s with rcv := r.2 })

/-- A party input to `W₀S`: refused for party `0`; the receiver's input for party `1`. -/
def w0sInput (i : Fin 2) (x : BatchInput P) (s : W0SState P) :
    Option (OTOutput P.Output) × W0SState P :=
  if i = 0 then (none, s)
  else
    let r := receiverInput x s.rcv
    (r.1, { s with rcv := r.2 })

/-- A classical network call of `W₀S`. -/
def w0sNetC : NetQ P → W0SState P → NetR P × W0SState P
  | .deliver i, s =>
    if i = 0 then (none, s)
    else
      match s.rcv.phase with
      | .start =>
        let r := receiverStart s.T s.rcv
        (r.1, { s with rcv := r.2 })
      | _ =>
        match s.sOut with
        | some m => s.recv m
        | none => (none, s)
  | .read i, s => (if i = 0 then s.sOut else s.rcv.out, s)
  | .inject i m, s => if i = 0 then { s with sOut := some m }.recv m else (none, s)
  | .ro _, s => (none, s)

/-- A network call of `W₀S`: the classical calls are `w0sNetC`; the coherent ones apply the
gates. -/
noncomputable def w0sNet : (q : NetQ P) → W0SState P →
    ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ LN P q) (fun _ : Empty => Empty) OracleSpec.empty)
      (RoutedNetR (OTOutput P.Output) (NetR P) × W0SState P)
  | .ro .mainQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .mainQuery)) (fun _ : Empty => Empty)
        OracleSpec.empty) (.inl (mainGateOp P s.T Function.Embedding.inr))
    return (.inr none, s)
  | .ro .bindQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .bindQuery)) (fun _ : Empty => Empty)
        OracleSpec.empty) (.inl (bindGateOp P s.Hb Function.Embedding.inr))
    return (.inr none, s)
  | .deliver i, s => pure (Prod.map .inr id (w0sNetC (.deliver i) s))
  | .read i, s => pure (Prod.map .inr id (w0sNetC (.read i) s))
  | .inject i m, s => pure (Prod.map .inr id (w0sNetC (.inject i m) s))

section World

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

variable (P)

/-- **The flat real world of the corrupt-sender case.** -/
noncomputable def W₀S (keyS : ProbComp P.KeyCoins) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) where
  State := W0SState P
  init := do
    let T ← ProbComp.uniform P.Table
    let Hb ← ProbComp.uniform P.BindTable
    let rc ← recvCoinsS P keyS
    return ⟨RState.init rc, T, Hb, none⟩
  handle
    | .inl (i, x) => fun s => pure (w0sInput i x s)
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr q) => fun s => w0sNet q s

/-- A network activation of `W₀S` is `w0sNet`. -/
theorem W₀S_handle_net (keyS : ProbComp P.KeyCoins) (q : NetQ P) (s : W0SState P) :
    (W₀S P keyS).handle (.inr (.inr q)) s = w0sNet q s := rfl

/-- A network activation of `W₀S`, run from `s`. -/
theorem W₀S_handle_run_net (keyS : ProbComp P.KeyCoins) (q : NetQ P) (s : W0SState P) :
    ((W₀S P keyS).handle (.inr (.inr q))).run s = w0sNet q s := rfl

end World

section Step0

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The state of `W₀S` that a state of the composite stands for: it forgets the sender, except its
last flight. -/
def w0sOf (s : PState P × RO.State P) : W0SState P := ⟨s.1.rcv, s.2.1, s.2.2, s.1.snd.out⟩

variable (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)

/-- The initial laws: the composite's, mapped by `w0sOf`, is `W₀S`'s; the sender's coins are
drawn and forgotten. -/
theorem step0S_init :
    (W₀S P keyS).init.eval =
      (((π P encS keyS κ {0}).routeCorrupt {0}).comp (ro P)).init.eval.map w0sOf := by
  simp only [W₀S, π, QMachine.routeCorrupt, ro, RO.init, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, w0sOf,
    SState.init, PMF.bind_const]

/-- A network activation of the composite: `netStep`, run against the oracle placed below it. -/
private theorem comp_handle_netS (q : NetQ P) (ps : PState P) (ts : RO.State P) :
    (fun x => (x.1, w0sOf x.2)) <$>
        ((((π P encS keyS κ {0}).routeCorrupt {0}).comp (ro P)).handle (.inr (.inr q))).run
          (ps, ts) =
      (fun x => (x.1, w0sOf x.2)) <$> (Equiv.prodAssoc _ _ _ <$>
        ((ro P).below Empty (Function.Embedding.refl _)).runFrom
          (netStep {0} q ps >>= fun p => pure (Sum.inr p.1, p.2)) ts) := by
  rw [QMachine.comp_handle_run_below]
  rfl

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem w0sNetC_deliver_one_start {s : W0SState P} (h : s.rcv.phase = .start) :
    w0sNetC (.deliver 1) s =
      ((receiverStart s.T s.rcv).1, { s with rcv := (receiverStart s.T s.rcv).2 }) := by
  obtain ⟨⟨c, σ, ph, out⟩, T, Hb, sOut⟩ := s
  cases h
  rfl

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem w0sNetC_deliver_one {s : W0SState P} (h : s.rcv.phase ≠ .start) :
    w0sNetC (.deliver 1) s = match s.sOut with
      | some m => s.recv m
      | none => (none, s) := by
  obtain ⟨⟨c, σ, ph, out⟩, T, Hb, sOut⟩ := s
  cases ph <;> first | exact absurd rfl h | rfl

/-- The activations: the composite's, with its state mapped by `w0sOf`, is `W₀S`'s. -/
theorem step0S_handle (q) (s) :
    (fun x => (x.1, w0sOf x.2)) <$>
        ((((π P encS keyS κ {0}).routeCorrupt {0}).comp (ro P)).handle q).run s =
      ((W₀S P keyS).handle q).run (w0sOf s) := by
  obtain ⟨ps, ts⟩ := s
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · rw [QMachine.comp_handle_run_below]
    rcases fin_two_cases i with rfl | rfl
    · rw [QMachine.routeCorrupt_handle_inl_of_mem _ _ (by decide)]
      rfl
    · rw [QMachine.routeCorrupt_handle_inl_of_notMem _ _ (by decide), π_handle_inl]
      rfl
  · rw [QMachine.comp_handle_run_below]
    rcases fin_two_cases i with rfl | rfl
    · rw [QMachine.routeCorrupt_handle_inr_inl_of_mem _ _ (by decide), π_handle_inl]
      rfl
    · rw [QMachine.routeCorrupt_handle_inr_inl_of_notMem _ _ (by decide)]
      rfl
  · refine (comp_handle_netS encS keyS κ q ps ts).trans ?_
    rw [Machine.runFrom_bind]
    have hR := answersReads_below (P := P) Empty
      (Function.Embedding.refl ((Empty ⊕ Empty) ⊕ LN P q)) ts
    rcases q with i | i | ⟨i, m⟩ | q
    · rcases fin_two_cases i with rfl | rfl
      · rfl
      · by_cases hph : ps.rcv.phase = .start
        · rw [netStep_deliver_one_start (by decide) hph, Machine.runFrom_bind,
            runFrom_receiverStartQ hR]
          show _ = pure (Prod.map Sum.inr id (w0sNetC (.deliver 1) (w0sOf (ps, ts))))
          rw [w0sNetC_deliver_one_start (s := w0sOf (ps, ts)) hph]
          rfl
        · rw [netStep_deliver_one (by decide) hph]
          show _ = pure (Prod.map Sum.inr id (w0sNetC (.deliver 1) (w0sOf (ps, ts))))
          rw [w0sNetC_deliver_one (s := w0sOf (ps, ts)) hph]
          change _ = pure (Prod.map Sum.inr id (match ps.snd.out with
            | some m => (w0sOf (ps, ts)).recv m
            | none => (none, w0sOf (ps, ts))))
          cases ps.snd.out with
          | none => rfl
          | some m =>
            dsimp only
            erw [recvProc_eq, Machine.runFrom_bind, runFrom_receiverOnQ hR]
            rfl
    · rfl
    · rcases fin_two_cases i with rfl | rfl
      · rw [show netStep {0} (.inject 0 m) ps =
            recvProc { ps with snd := { ps.snd with out := some m } } m from rfl,
          recvProc_eq, Machine.runFrom_bind, runFrom_receiverOnQ hR]
        rfl
      · rfl
    · cases q
      · simp only [netStep, Machine.runFrom_bind, Machine.runFrom_query, StateT.run, CohQ.toPort,
          Machine.runFrom_pure, bind_assoc, pure_bind, map_bind, map_pure, W₀S_handle_net, w0sNet]
        rfl
      · simp only [netStep, Machine.runFrom_bind, Machine.runFrom_query, StateT.run, CohQ.toPort,
          Machine.runFrom_pure, bind_assoc, pure_bind, map_bind, map_pure, W₀S_handle_net, w0sNet]
        rfl

variable (P) in
/-- **Step 0**: the corruption-routed protocol with its oracle is the flat world `W₀S`, for every
program on the routed interface and every state of its wires. -/
theorem step0S {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (((π P encS keyS κ {0}).routeCorrupt {0}).comp (ro P)).run Y ρ = (W₀S P keyS).run Y ρ :=
  QMachine.run_eq_of_map _ _ w0sOf (step0S_init encS keyS κ) (step0S_handle encS keyS κ) Y ρ

variable (P) in
/-- **The real execution with the sender corrupted is the adversary in front of `W₀S`.** -/
theorem exec_eq_W₀S {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
    (A : QExecAdversary 2 (BatchInput P) (OTOutput P.Output) (NetQ P) (NetR P) AdvQ AdvR
      (fun _ => LP P) (fun _ => LN P) LAdv)
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {β : Type}
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (qExecMachine (batchOT P encS keyS) A κ {0}).run Z ρ =
      (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (W₀S P keyS)).run Z ρ := by
  refine (qExecMachine_comp_run (π P encS keyS) (fun _ => ro P) A κ {0} Z ρ).trans ?_
  rw [QMachine.run_comp_assoc]
  exact QMachine.run_comp_congr _ (fun Y σ => step0S P encS keyS κ Y σ) Z ρ

end Step0

end EchoOT.BatchOTq.Sender
