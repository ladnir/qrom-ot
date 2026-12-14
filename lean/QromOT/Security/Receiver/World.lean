module

public import QromOT.Protocol.Interactive.Machine
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds

/-!
# The flat real world `W₀` of the corrupt-receiver case, and step 0

`W₀ P encS` is one machine, written directly, for the real execution with the receiver corrupted,
`((π P encS keyS κ {1}).routeCorrupt {1}).comp (ro P)`: the honest sender with its coins, the
tables `T` and `Hb`, and the one bit of the corrupted receiver that `π` keeps, its last injected
flight `rOut`. Its register type is that of the composite, `Empty ⊕ Empty`, and its interface is
the routed one.

* Party port: `(0, x)` is the sender's input; `(1, x)` is refused (`routeCorrupt`).
* Adversary inputs for a party, `.inr (.inl (i, x))`: refused for `i = 0` (`routeCorrupt`) and
  ignored by `π` for the corrupted `i = 1`; the reply is `.inl none` either way.
* `deliver 0`: the sender processes `rOut`, if any. `deliver 1`: ignored.
* `read 0`: the sender's last flight; `read 1`: `rOut`.
* `inject 1 m`: `rOut := m`, and the sender processes `m`. `inject 0 m`: ignored.
* `ro mainQuery`, `ro bindQuery`: the XOR gate of `mainFun P T`, resp. `bindFun P Hb`, on the lent
  wires, which lie at `Function.Embedding.inr` in the activation's wires `(Empty ⊕ Empty) ⊕ LN`.
  Hosted below a caller, `QMachine.host` places them through `wireMap (resolve e)`.

The receiver's coins and the rest of its state are not kept: the corrupted receiver never acts in
`π`. So `W₀` does not take `keyS`.

## Main results

* `step0`: `(((π P encS keyS κ {1}).routeCorrupt {1}).comp (ro P)).run Y ρ = (W₀ P encS).run Y ρ`
  for every program `Y`, by `QMachine.run_eq_of_map` with the state map `w0Of`.
* `exec_eq_W₀`: the real execution is the adversary, lifted past the party port, in front of `W₀`:
  `(qExecMachine (batchOT P encS keyS) A κ {1}).run Z ρ = ((A.liftRight).comp (W₀ P encS)).run Z ρ`.
-/

@[expose] public section

namespace QromOT.BatchOTq

open QromOT.BatchOT Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable (P : Params)

/-- The routed exports' lending: the party port's (nothing), and the routed network port's. -/
abbrev RLend : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P) → Type :=
  Sum.elim (LP P) (Sum.elim (LP P) (LN P))

/-- The routed interface of `batchOT`. -/
abbrev RSpec : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P) → Type :=
  protocolSpec 2 (BatchInput P) (OTOutput P.Output) (RoutedNetQ 2 (BatchInput P) (NetQ P))
    (RoutedNetR (OTOutput P.Output) (NetR P))

/-- The state of `W₀`: the sender's state, the tables, and the corrupted receiver's last flight. -/
structure W0State : Type where
  /-- The honest sender, with its coins. -/
  snd : SState P
  /-- The main table. -/
  T : P.Table
  /-- The packet hash. -/
  Hb : P.BindTable
  /-- The corrupted receiver's last injected flight. -/
  rOut : Option (Flight P)

variable {P}

/-- The sender processes `m`, in `W₀`. -/
def W0State.send (s : W0State P) (m : Flight P) : NetR P × W0State P :=
  let r := senderOn s.T s.Hb s.snd m
  (r.1, { s with snd := r.2 })

/-- A party input to `W₀`: the sender's input for party `0`; refused for party `1`. -/
def w0Input (i : Fin 2) (x : BatchInput P) (s : W0State P) :
    Option (OTOutput P.Output) × W0State P :=
  if i = 0 then
    let r := senderInput x s.snd
    (r.1, { s with snd := r.2 })
  else (none, s)

/-- A classical network call of `W₀`. -/
def w0NetC : NetQ P → W0State P → NetR P × W0State P
  | .deliver i, s =>
    if i = 0 then
      match s.rOut with
      | some m => s.send m
      | none => (none, s)
    else (none, s)
  | .read i, s => (if i = 0 then s.snd.out else s.rOut, s)
  | .inject i m, s => if i = 0 then (none, s) else { s with rOut := some m }.send m
  | .ro _, s => (none, s)

/-- A network call of `W₀`: the classical calls are `w0NetC`; the coherent ones apply the gates. -/
noncomputable def w0Net : (q : NetQ P) → W0State P →
    ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ LN P q) (fun _ : Empty => Empty) OracleSpec.empty)
      (RoutedNetR (OTOutput P.Output) (NetR P) × W0State P)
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
  | .deliver i, s => pure (Prod.map .inr id (w0NetC (.deliver i) s))
  | .read i, s => pure (Prod.map .inr id (w0NetC (.read i) s))
  | .inject i m, s => pure (Prod.map .inr id (w0NetC (.inject i m) s))

section World

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt]

variable (P)

/-- **The flat real world of the corrupt-receiver case.** -/
noncomputable def W₀ (encS : ProbComp P.EncCoins) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) where
  State := W0State P
  init := do
    let T ← ProbComp.uniform P.Table
    let Hb ← ProbComp.uniform P.BindTable
    let sc ← sendCoinsS P encS
    return ⟨SState.init sc, T, Hb, none⟩
  handle
    | .inl (i, x) => fun s => pure (w0Input i x s)
    | .inr (.inl _) => fun s => pure (.inl none, s)
    | .inr (.inr q) => fun s => w0Net q s

/-- A network activation of `W₀` is `w0Net`. -/
theorem W₀_handle_net (encS : ProbComp P.EncCoins) (q : NetQ P) (s : W0State P) :
    (W₀ P encS).handle (.inr (.inr q)) s = w0Net q s := rfl

end World

section Step0

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The state of `W₀` that a state of the composite stands for: it forgets the receiver, except its
last flight. -/
def w0Of (s : PState P × RO.State P) : W0State P := ⟨s.1.snd, s.2.1, s.2.2, s.1.rcv.out⟩

variable (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)

/-- A party input to `π` is `partyStep`. -/
theorem π_handle_inl (C : Finset (Fin 2)) (i : Fin 2) (x : BatchInput P) :
    (π P encS keyS κ C).handle (.inl (i, x)) = fun s => pure (partyStep C i x s) := rfl

/-- A network call of `π` is `netStep`. -/
theorem π_handle_inr (C : Finset (Fin 2)) (q : NetQ P) :
    (π P encS keyS κ C).handle (.inr q) = fun s => netStep C q s := rfl

/-- The initial laws: the composite's, mapped by `w0Of`, is `W₀`'s; the receiver's coins are
drawn and forgotten. -/
theorem step0_init :
    (W₀ P encS).init.eval =
      (((π P encS keyS κ {1}).routeCorrupt {1}).comp (ro P)).init.eval.map w0Of := by
  simp only [W₀, π, QMachine.routeCorrupt, ro, RO.init, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, w0Of,
    RState.init, PMF.bind_const]

/-- A network activation of the composite: `netStep`, run against the oracle placed below it. -/
private theorem comp_handle_net (q : NetQ P) (ps : PState P) (ts : RO.State P) :
    (fun x => (x.1, w0Of x.2)) <$>
        ((((π P encS keyS κ {1}).routeCorrupt {1}).comp (ro P)).handle (.inr (.inr q))).run
          (ps, ts) =
      (fun x => (x.1, w0Of x.2)) <$> (Equiv.prodAssoc _ _ _ <$>
        ((ro P).below Empty (Function.Embedding.refl _)).runFrom
          (netStep {1} q ps >>= fun p => pure (Sum.inr p.1, p.2)) ts) := by
  rw [QMachine.comp_handle_run_below]
  rfl

/-- The activations: the composite's, with its state mapped by `w0Of`, is `W₀`'s. -/
theorem step0_handle (q) (s) :
    (fun x => (x.1, w0Of x.2)) <$>
        ((((π P encS keyS κ {1}).routeCorrupt {1}).comp (ro P)).handle q).run s =
      ((W₀ P encS).handle q).run (w0Of s) := by
  obtain ⟨ps, ts⟩ := s
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · rw [QMachine.comp_handle_run_below]
    rcases fin_two_cases i with rfl | rfl
    · rw [QMachine.routeCorrupt_handle_inl_of_notMem _ _ (by decide), π_handle_inl]
      rfl
    · rw [QMachine.routeCorrupt_handle_inl_of_mem _ _ (by decide)]
      rfl
  · rw [QMachine.comp_handle_run_below]
    rcases fin_two_cases i with rfl | rfl
    · rw [QMachine.routeCorrupt_handle_inr_inl_of_notMem _ _ (by decide)]
      rfl
    · rw [QMachine.routeCorrupt_handle_inr_inl_of_mem _ _ (by decide), π_handle_inl]
      rfl
  · refine (comp_handle_net encS keyS κ q ps ts).trans ?_
    rw [Machine.runFrom_bind]
    have hR := answersReads_below (P := P) Empty
      (Function.Embedding.refl ((Empty ⊕ Empty) ⊕ LN P q)) ts
    rcases q with i | i | ⟨i, m⟩ | q
    · rcases fin_two_cases i with rfl | rfl
      · obtain ⟨⟨rc, σ, rph, rout⟩, snd⟩ := ps
        cases rout with
        | none => rfl
        | some m =>
          rw [show netStep {1} (.deliver 0) ⟨⟨rc, σ, rph, some m⟩, snd⟩ =
            sendProc ⟨⟨rc, σ, rph, some m⟩, snd⟩ m from rfl, runFrom_sendProc hR]
          rfl
      · rfl
    · rfl
    · rcases fin_two_cases i with rfl | rfl
      · rfl
      · rw [show netStep {1} (.inject 1 m) ps =
            sendProc { ps with rcv := { ps.rcv with out := some m } } m from rfl,
          runFrom_sendProc hR]
        rfl
    · cases q
      · simp only [netStep, Machine.runFrom_bind, Machine.runFrom_query, StateT.run, CohQ.toPort,
          Machine.runFrom_pure, bind_assoc, pure_bind, map_bind, map_pure, W₀_handle_net, w0Net]
        rfl
      · simp only [netStep, Machine.runFrom_bind, Machine.runFrom_query, StateT.run, CohQ.toPort,
          Machine.runFrom_pure, bind_assoc, pure_bind, map_bind, map_pure, W₀_handle_net, w0Net]
        rfl

variable (P) in
/-- **Step 0**: the corruption-routed protocol with its oracle is the flat world `W₀`, for every
program on the routed interface and every state of its wires. -/
theorem step0 {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (((π P encS keyS κ {1}).routeCorrupt {1}).comp (ro P)).run Y ρ = (W₀ P encS).run Y ρ :=
  QMachine.run_eq_of_map _ _ w0Of (step0_init encS keyS κ) (step0_handle encS keyS κ) Y ρ

variable (P) in
/-- **The real execution with the receiver corrupted is the adversary in front of `W₀`.** -/
theorem exec_eq_W₀ {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
    (A : QExecAdversary 2 (BatchInput P) (OTOutput P.Output) (NetQ P) (NetR P) AdvQ AdvR
      (fun _ => LP P) (fun _ => LN P) LAdv)
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {β : Type}
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (qExecMachine (batchOT P encS keyS) A κ {1}).run Z ρ =
      (((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (W₀ P encS)).run Z ρ := by
  refine (qExecMachine_comp_run (π P encS keyS) (fun _ => ro P) A κ {1} Z ρ).trans ?_
  rw [QMachine.run_comp_assoc]
  exact QMachine.run_comp_congr _ (fun Y σ => step0 P encS keyS κ Y σ) Z ρ

end Step0

end QromOT.BatchOTq
