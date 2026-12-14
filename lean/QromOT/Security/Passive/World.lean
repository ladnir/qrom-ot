module

public import QromOT.Security.Sender.World

/-!
# The flat real world `W₀P` of the passive case, and step 0

`W₀P P encS keyS` is one machine, written directly, for the real execution with no party
corrupted, `((π P encS keyS κ ∅).routeCorrupt ∅).comp (ro P)`: both honest parties with their
coins, and the tables `T` and `Hb`. Its register type is that of the composite, `Empty ⊕ Empty`,
and its interface is the routed one (`RLend P`, `RSpec P` of `Receiver/World.lean`).

* Party port: `(0, x)` is the sender's input, `(1, x)` the receiver's (`partyStep ∅`).
* Adversary inputs for a party, `.inr (.inl (i, x))`: refused for both `i` (`routeCorrupt ∅`); the
  reply is `.inl none`.
* `deliver 0`: the sender processes the receiver's last flight, if any. `deliver 1`: in phase
  `start`, the receiver's flight 1; otherwise the receiver processes the sender's last flight, if
  any.
* `read 0`: the sender's last flight; `read 1`: the receiver's.
* `inject i m`: ignored (no party is corrupted).
* `ro mainQuery`, `ro bindQuery`: the XOR gates of `mainFun P T` and `bindFun P Hb` on the lent
  wires, at `Function.Embedding.inr` in `(Empty ⊕ Empty) ⊕ LN`.

## Main results

* `step0P`: `(((π P encS keyS κ ∅).routeCorrupt ∅).comp (ro P)).run Y ρ = (W₀P P encS keyS).run Y
  ρ`, by `QMachine.run_eq_of_map` with the state map `w0pOf`.
* `exec_eq_W₀P`: the real execution with no party corrupted is the adversary, lifted past the
  party port, in front of `W₀P`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Passive

open QromOT.BatchOT QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum

variable {P : Params}

/-! ### The flat world -/

variable (P) in
/-- The state of `W₀P`: both honest parties, and the tables. -/
structure W0PState : Type where
  /-- The honest receiver, with its coins. -/
  rcv : RState P
  /-- The honest sender, with its coins. -/
  snd : SState P
  /-- The main table. -/
  T : P.Table
  /-- The packet hash. -/
  Hb : P.BindTable

/-- The sender processes `m`, in `W₀P`. -/
def W0PState.send (s : W0PState P) (m : Flight P) : NetR P × W0PState P :=
  let r := senderOn s.T s.Hb s.snd m
  (r.1, { s with snd := r.2 })

/-- The receiver processes `m`, in `W₀P`. -/
def W0PState.recv (s : W0PState P) (m : Flight P) : NetR P × W0PState P :=
  let r := receiverOn s.T s.Hb s.rcv m
  (r.1, { s with rcv := r.2 })

/-- A party input to `W₀P`: the sender's input for party `0`, the receiver's for party `1`. -/
def w0pInput (i : Fin 2) (x : BatchInput P) (s : W0PState P) :
    Option (OTOutput P.Output) × W0PState P :=
  if i = 0 then
    let r := senderInput x s.snd
    (r.1, { s with snd := r.2 })
  else
    let r := receiverInput x s.rcv
    (r.1, { s with rcv := r.2 })

/-- A classical network call of `W₀P`, as `netStep ∅`. -/
def w0pNetC : NetQ P → W0PState P → NetR P × W0PState P
  | .deliver i, s =>
    if i = 0 then
      match s.rcv.out with
      | some m => s.send m
      | none => (none, s)
    else
      match s.rcv.phase with
      | .start =>
        let r := receiverStart s.T s.rcv
        (r.1, { s with rcv := r.2 })
      | _ =>
        match s.snd.out with
        | some m => s.recv m
        | none => (none, s)
  | .read i, s => (if i = 0 then s.snd.out else s.rcv.out, s)
  | .inject _ _, s => (none, s)
  | .ro _, s => (none, s)

/-- A network call of `W₀P`: the classical calls are `w0pNetC`; the coherent ones apply the
gates. -/
noncomputable def w0pNet : (q : NetQ P) → W0PState P →
    ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ LN P q) (fun _ : Empty => Empty) OracleSpec.empty)
      (RoutedNetR (OTOutput P.Output) (NetR P) × W0PState P)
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
  | .deliver i, s => pure (Prod.map .inr id (w0pNetC (.deliver i) s))
  | .read i, s => pure (Prod.map .inr id (w0pNetC (.read i) s))
  | .inject i m, s => pure (Prod.map .inr id (w0pNetC (.inject i m) s))

section World

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

variable (P)

/-- **The flat real world of the passive case.** -/
noncomputable def W₀P (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) where
  State := W0PState P
  init := do
    let T ← ProbComp.uniform P.Table
    let Hb ← ProbComp.uniform P.BindTable
    let rc ← recvCoinsS P keyS
    let sc ← sendCoinsS P encS
    return ⟨RState.init rc, SState.init sc, T, Hb⟩
  handle
    | .inl (i, x) => fun s => pure (w0pInput i x s)
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr q) => fun s => w0pNet q s

/-- A network activation of `W₀P` is `w0pNet`. -/
theorem W₀P_handle_net (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (q : NetQ P)
    (s : W0PState P) : (W₀P P encS keyS).handle (.inr (.inr q)) s = w0pNet q s := rfl

end World

section Step0

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The state of `W₀P` that a state of the composite stands for: the same parties and tables. -/
def w0pOf (s : PState P × RO.State P) : W0PState P := ⟨s.1.rcv, s.1.snd, s.2.1, s.2.2⟩

variable (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)

/-- The initial laws: the composite's, mapped by `w0pOf`, is `W₀P`'s. -/
theorem step0P_init :
    (W₀P P encS keyS).init.eval =
      (((π P encS keyS κ ∅).routeCorrupt ∅).comp (ro P)).init.eval.map w0pOf := by
  simp only [W₀P, π, QMachine.routeCorrupt, ro, RO.init, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, w0pOf]

/-- A network activation of the composite: `netStep`, run against the oracle placed below it. -/
private theorem comp_handle_netP (q : NetQ P) (ps : PState P) (ts : RO.State P) :
    (fun x => (x.1, w0pOf x.2)) <$>
        ((((π P encS keyS κ ∅).routeCorrupt ∅).comp (ro P)).handle (.inr (.inr q))).run
          (ps, ts) =
      (fun x => (x.1, w0pOf x.2)) <$> (Equiv.prodAssoc _ _ _ <$>
        ((ro P).below Empty (Function.Embedding.refl _)).runFrom
          (netStep ∅ q ps >>= fun p => pure (Sum.inr p.1, p.2)) ts) := by
  rw [QMachine.comp_handle_run_below]
  rfl

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem w0pNetC_deliver_one_start {s : W0PState P} (h : s.rcv.phase = .start) :
    w0pNetC (.deliver 1) s =
      ((receiverStart s.T s.rcv).1, { s with rcv := (receiverStart s.T s.rcv).2 }) := by
  obtain ⟨⟨c, σ, ph, out⟩, snd, T, Hb⟩ := s
  cases h
  rfl

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem w0pNetC_deliver_one {s : W0PState P} (h : s.rcv.phase ≠ .start) :
    w0pNetC (.deliver 1) s = match s.snd.out with
      | some m => s.recv m
      | none => (none, s) := by
  obtain ⟨⟨c, σ, ph, out⟩, snd, T, Hb⟩ := s
  cases ph <;> first | exact absurd rfl h | rfl

/-- The activations: the composite's, with its state mapped by `w0pOf`, is `W₀P`'s. -/
theorem step0P_handle (q) (s) :
    (fun x => (x.1, w0pOf x.2)) <$>
        ((((π P encS keyS κ ∅).routeCorrupt ∅).comp (ro P)).handle q).run s =
      ((W₀P P encS keyS).handle q).run (w0pOf s) := by
  obtain ⟨ps, ts⟩ := s
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · rw [QMachine.comp_handle_run_below,
      QMachine.routeCorrupt_handle_inl_of_notMem _ _ (Finset.notMem_empty i), π_handle_inl]
    rcases fin_two_cases i with rfl | rfl <;> rfl
  · rw [QMachine.comp_handle_run_below,
      QMachine.routeCorrupt_handle_inr_inl_of_notMem _ _ (Finset.notMem_empty i)]
    rfl
  · refine (comp_handle_netP encS keyS κ q ps ts).trans ?_
    rw [Machine.runFrom_bind]
    have hR := answersReads_below (P := P) Empty
      (Function.Embedding.refl ((Empty ⊕ Empty) ⊕ LN P q)) ts
    rcases q with i | i | ⟨i, m⟩ | q
    · rcases fin_two_cases i with rfl | rfl
      · obtain ⟨⟨rc, σ, rph, rout⟩, snd⟩ := ps
        cases rout with
        | none => rfl
        | some m =>
          rw [show netStep ∅ (.deliver 0) ⟨⟨rc, σ, rph, some m⟩, snd⟩ =
            sendProc ⟨⟨rc, σ, rph, some m⟩, snd⟩ m from rfl, runFrom_sendProc hR]
          rfl
      · by_cases hph : ps.rcv.phase = .start
        · rw [netStep_deliver_one_start (by decide) hph, Machine.runFrom_bind,
            Sender.runFrom_receiverStartQ hR]
          show _ = pure (Prod.map Sum.inr id (w0pNetC (.deliver 1) (w0pOf (ps, ts))))
          rw [w0pNetC_deliver_one_start (s := w0pOf (ps, ts)) hph]
          rfl
        · rw [netStep_deliver_one (by decide) hph]
          show _ = pure (Prod.map Sum.inr id (w0pNetC (.deliver 1) (w0pOf (ps, ts))))
          rw [w0pNetC_deliver_one (s := w0pOf (ps, ts)) hph]
          change _ = pure (Prod.map Sum.inr id (match ps.snd.out with
            | some m => (w0pOf (ps, ts)).recv m
            | none => (none, w0pOf (ps, ts))))
          cases ps.snd.out with
          | none => rfl
          | some m =>
            dsimp only
            erw [recvProc_eq, Machine.runFrom_bind, Sender.runFrom_receiverOnQ hR]
            rfl
    · rfl
    · rfl
    · cases q
      · simp only [netStep, Machine.runFrom_bind, Machine.runFrom_query, StateT.run, CohQ.toPort,
          Machine.runFrom_pure, bind_assoc, pure_bind, map_bind, map_pure, W₀P_handle_net, w0pNet]
        rfl
      · simp only [netStep, Machine.runFrom_bind, Machine.runFrom_query, StateT.run, CohQ.toPort,
          Machine.runFrom_pure, bind_assoc, pure_bind, map_bind, map_pure, W₀P_handle_net, w0pNet]
        rfl

variable (P) in
/-- **Step 0**: the corruption-routed protocol with no party corrupted, with its oracle, is the flat
world `W₀P`, for every program on the routed interface and every state of its wires. -/
theorem step0P {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (((π P encS keyS κ ∅).routeCorrupt ∅).comp (ro P)).run Y ρ = (W₀P P encS keyS).run Y ρ :=
  QMachine.run_eq_of_map _ _ w0pOf (step0P_init encS keyS κ) (step0P_handle encS keyS κ) Y ρ

variable (P) in
/-- **The real execution with no party corrupted is the adversary in front of `W₀P`.** -/
theorem exec_eq_W₀P {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
    (A : QExecAdversary 2 (BatchInput P) (OTOutput P.Output) (NetQ P) (NetR P) AdvQ AdvR
      (fun _ => LP P) (fun _ => LN P) LAdv)
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {β : Type}
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (qExecMachine (batchOT P encS keyS) A κ ∅).run Z ρ =
      (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (W₀P P encS keyS)).run Z ρ := by
  refine (qExecMachine_comp_run (π P encS keyS) (fun _ => ro P) A κ ∅ Z ρ).trans ?_
  rw [QMachine.run_comp_assoc]
  exact QMachine.run_comp_congr _ (fun Y σ => step0P P encS keyS κ Y σ) Z ρ

end Step0

end QromOT.BatchOTq.Passive
