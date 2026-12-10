module

public import EchoOT.BatchOTq.Passive.Statement
public import EchoOT.BatchOTq.Passive.SimP.Ideal

/-!
# The both-corrupt case (`C = {0, 1}`): the simulator `simB` and `bothCase`

With both parties corrupted, `π` does nothing on its own (`Protocol/Machine.lean`):

* the environment's party inputs are refused by `routeCorrupt univ` (`Quantum/Combinators.lean`);
* the adversary's party inputs reach `partyStep univ`, which ignores them;
* `deliver i` is ignored; `inject i m` stores `m` as party `i`'s last flight and nobody processes
  it (the other party is corrupted too); `read i` returns party `i`'s last flight;
* `ro q` is the random oracle's coherent port `q`.

So `batchOT κ univ` is a relay of two flight slots in front of the random oracle; the coins that `π`
draws at `init` are never used.

`simB P : Simulator P Empty` answers the adversary's routed network port exactly so: its state is
its own main table `T` and packet hash `Hb` (its emulation of the random oracle) and the two flight
slots. It never calls `fbatchOT`, whose state stays `{}`; the environment's party inputs are refused
by the same `routeCorrupt univ` on the ideal side.

## Main definitions

* `BSt`, `simNetB`, `simB`, `WidB`.

## Main results

* `realB_eq_widB`: the corruption-routed protocol with its oracle, at `C = univ`, is the closed
  ideal machine `WidB` (`QMachine.run_eq_of_map` with the map `bOf`, which forgets the parties'
  coins, inputs and phases).
* `bothCase`: `BothCase P encS keyS (fun _ => simB P)`.
* `simB_isBounded`: `(simB P).IsBounded 2`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Passive.SimP

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq.Receiver.Sim (FQ FRep FLend FSpec)

variable {P : Params}

/-! ### The simulator -/

variable (P) in
/-- **The state of `simB`**: its oracle emulation and the two flight slots. -/
structure BSt : Type where
  /-- The main table. -/
  T : P.Table
  /-- The packet hash. -/
  Hb : P.BindTable
  /-- The sender's (party `0`'s) last flight, as injected. -/
  sout : Option (Flight P)
  /-- The receiver's (party `1`'s) last flight, as injected. -/
  rout : Option (Flight P)

/-- A network call of `simB`, as `netStep univ`: `deliver` is ignored, `inject i m` stores `m` as
party `i`'s last flight, `read i` returns it, and the coherent ports apply the gates of the
simulator's own tables. -/
noncomputable def simNetB : (q : NetQ P) → BSt P →
    ProbOracleComp (QPorts (Empty ⊕ LN P q) (FLend P) (FSpec P))
      (RoutedNetR (OTOutput P.Output) (NetR P) × BSt P)
  | .deliver _, s => pure (.inr none, s)
  | .read i, s => pure (.inr (if i = 0 then s.sout else s.rout), s)
  | .inject i m, s =>
    pure (.inr none, if i = 0 then { s with sout := some m } else { s with rout := some m })
  | .ro .mainQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts (Empty ⊕ LN P (.ro .mainQuery)) (FLend P) (FSpec P))
      (.inl (mainGateOp P s.T Function.Embedding.inr))
    return (.inr none, s)
  | .ro .bindQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts (Empty ⊕ LN P (.ro .bindQuery)) (FLend P) (FSpec P))
      (.inl (bindGateOp P s.Hb Function.Embedding.inr))
    return (.inr none, s)

variable [Nonempty P.Table]

variable (P) in
/-- **The simulator of the both-corrupt case**: the relay of `π κ univ` in front of its own
emulation of the random oracle. It answers the adversary's party inputs `.inl none`, as
`partyStep univ` does, and never calls `fbatchOT`. -/
noncomputable def simB : Simulator P Empty where
  State := BSt P
  init := do
    let T ← ProbComp.uniform P.Table
    let Hb ← ProbComp.uniform P.BindTable
    return ⟨T, Hb, none, none⟩
  handle
    | .inl _ => fun s => pure (.inl none, s)
    | .inr q => fun s => simNetB q s

/-! ### The call budget -/

section Budget

open OracleComp (IsQueryBounded IsCostBounded)

variable (P) in
/-- **The budget of `simB`**: two uniform draws at `init`, at most one gate per activation. -/
theorem simB_isBounded : (simB P).IsBounded 2 := by
  have u := uniform_isQueryBounded
  refine ⟨((u _).bind fun _ => (u _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega),
    fun q s => ?_⟩
  rcases q with x | q
  · exact .pure _ _
  · cases q with
    | deliver i => exact .pure _ _
    | read i => exact .pure _ _
    | inject i m => exact .pure _ _
    | ro c =>
      cases c <;> exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by omega)

end Budget

/-! ### The closed ideal machine -/

variable (P) in
/-- The ideal protocol of `fbatchOT` at `κ`, with both parties corrupted. -/
noncomputable abbrev FqB (κ : ℕ) :=
  ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol κ Finset.univ

variable (P) in
/-- `simB`, lifted past the party port. -/
noncomputable abbrev simLiftB :=
  (simB P).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))

variable (P) in
/-- **The closed ideal machine** of the both-corrupt case: `simB`, lifted past the party port, in
front of the corruption-routed `fbatchOT`. -/
noncomputable def WidB (κ : ℕ) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) :=
  (simLiftB P).comp ((FqB P κ).routeCorrupt Finset.univ)

/-- The state of the closed ideal machine that a state of the real composite stands for: the tables
and the two last flights; `fbatchOT` untouched. -/
def bOf (s : PState P × RO.State P) : BSt P × BatchState P :=
  (⟨s.2.1, s.2.2, s.1.snd.out, s.1.rcv.out⟩, {})

section Real

variable [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)

/-- The initial laws: the real composite's, mapped by `bOf`, is the closed ideal machine's; the
parties' coins are drawn and forgotten. -/
theorem widB_init :
    (WidB P κ).init.eval =
      (((π P encS keyS κ Finset.univ).routeCorrupt Finset.univ).comp (ro P)).init.eval.map bOf := by
  show (((pure {} : ProbComp (BatchState P)) >>= fun sP =>
    (simB P).init >>= fun sA => pure (sA, sP)) : ProbComp (BSt P × BatchState P)).eval = _
  simp only [simB, π, QMachine.routeCorrupt, ro, RO.init, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, bOf, RState.init, SState.init,
    PMF.bind_const]

/-- A network activation of the real composite: `netStep univ`, run against the oracle below it. -/
private theorem comp_handle_netB (q : NetQ P) (ps : PState P) (ts : RO.State P) :
    (fun x => (x.1, bOf x.2)) <$>
        ((((π P encS keyS κ Finset.univ).routeCorrupt Finset.univ).comp (ro P)).handle
          (.inr (.inr q))).run (ps, ts) =
      (fun x => (x.1, bOf x.2)) <$> (Equiv.prodAssoc _ _ _ <$>
        ((ro P).below Empty (Function.Embedding.refl _)).runFrom
          (netStep Finset.univ q ps >>= fun p => pure (Sum.inr p.1, p.2)) ts) := by
  rw [QMachine.comp_handle_run_below]
  rfl

/-- **The activations**: the real composite's, with its state mapped by `bOf`, is the closed ideal
machine's. -/
theorem widB_handle (q : PIdx P) (s : PState P × RO.State P) :
    (fun x => (x.1, bOf x.2)) <$>
        ((((π P encS keyS κ Finset.univ).routeCorrupt Finset.univ).comp (ro P)).handle q).run s =
      ((WidB P κ).handle q).run (bOf s) := by
  obtain ⟨ps, ts⟩ := s
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · rcases fin_two_cases i with rfl | rfl <;> rfl
  · rcases fin_two_cases i with rfl | rfl <;> rfl
  · refine (comp_handle_netB encS keyS κ q ps ts).trans ?_
    rcases q with i | i | ⟨i, m⟩ | q
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · rfl
    · rcases fin_two_cases i with rfl | rfl <;> rfl
    · cases q
      · simp only [netStep, StateT.run, CohQ.toPort, bind_assoc, pure_bind]
        rfl
      · simp only [netStep, StateT.run, CohQ.toPort, bind_assoc, pure_bind]
        rfl

variable (P) in
/-- **The real composite at `C = univ` is the closed ideal machine**, for every program on the
routed interface and every state of its wires. -/
theorem realB_eq_widB {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    {α : Type} (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (((π P encS keyS κ Finset.univ).routeCorrupt Finset.univ).comp (ro P)).run Y ρ =
      (WidB P κ).run Y ρ :=
  QMachine.run_eq_of_map _ _ bOf (widB_init encS keyS κ) (widB_handle encS keyS κ) Y ρ

end Real

/-! ### The both-corrupt case -/

variable [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

variable (P) in
/-- **The both-corrupt case**: with both parties corrupted, the real execution of `batchOT` and the
ideal execution of `fbatchOT` with the adversary in front of `simB` are equal. -/
theorem bothCase (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :
    BothCase P encS keyS (fun _ => simB P) := by
  intro AdvQ AdvR LAdv A κ WZ _ Ref _ _ α Z ρ
  have h1 :
      qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (idealAdv A (fun _ => simB P)) κ Finset.univ =
      (((A κ Finset.univ).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (simLiftB P)).comp ((FqB P κ).routeCorrupt Finset.univ) := by
    simp only [qExecMachine, idealAdv]
    rw [QMachine.liftRight_comp]
  refine (qExecMachine_comp_run (π P encS keyS) (fun _ => ro P) A κ Finset.univ Z ρ).trans ?_
  refine (QMachine.run_comp_assoc _ _ _ Z ρ).trans ?_
  refine (QMachine.run_comp_congr _ (fun Y σ => realB_eq_widB P encS keyS κ Y σ) Z ρ).trans ?_
  rw [h1]
  exact (QMachine.run_comp_assoc _ _ _ Z ρ).symm

end EchoOT.BatchOTq.Passive.SimP
