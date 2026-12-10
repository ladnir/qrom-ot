module

public import EchoOT.BatchOTq.Receiver.Statement
public import EchoOT.BatchOTq.Oracle.Refresh

/-!
# The salt step on a flat world (steps 5 and 7)

Steps 5 (Salt) and 7 (Unsalt) of the corrupt-receiver chain are one oracle step, applied to two
flat worlds. This file proves the step once, for a family of flat worlds built from a classical
*core*, and checks that the honest sender of `W₀` is such a core.

## The family

A core `C : Core P K` on a classical state type `K` gives

* `C.cstep q T k`: the classical activation `q` (a party input, an adversary input for a party,
  `deliver`, `read`, `inject`) from the core `k`, with the main table `T` in hand;
* `C.bt k`: the bind table whose gate `ro bindQuery` applies;
* `C.ζ k`: the out-salt; `C.withSalt k n`: the core `k` with out-salt `n`;
* `C.trig k`: whether the trigger has happened.

The flat machine `flatMachine C init` has the register `Empty ⊕ Empty` and the interface
`(RLend P, RSpec P)` of `W₀`. Its state `FState P K` is a core with two tables, `cur` and `spare`.

* `ro mainQuery` applies the XOR gate of `mainFun P cur`; `ro bindQuery` that of
  `bindFun P (C.bt core)`. The reply is `.inr none`, and the state does not change.
* A classical activation `q` (`flatStep`): if the trigger has not happened and
  `C.cstep q cur core` sets it, the activation *fires*: it runs `C.cstep q` on the table
  `G cur spare (C.ζ core) = (outSlice ζ).piecewise spare cur` instead, and both tables become that
  table. Otherwise it runs `C.cstep q cur`, and the tables stay.

The two sides of the step are the two inits of one machine (S2):

* `oneWorld C kInit`, from `(k, T, T)`: the table is `T` throughout, since `G T T n = T`;
* `saltWorld C kInit`, from `(k, T, U)`: the table is `T` until the trigger, and
  `(outSlice ζ).piecewise U T` from the activation that fires it on.

## Conditions on the core (`Core.Gated`)

* **Read gating** (`read_gated`): before the trigger, an activation that does not set it depends
  on the table only off `outSlice (C.ζ k)`.
* **Salt blindness** (`step_withSalt`, `fire_withSalt`): before the trigger, an activation that
  does not set it ignores the out-salt and keeps it; and whether an activation sets the trigger
  does not depend on the out-salt.
* `withSalt` sets `ζ` (`ζ_withSalt`) and changes neither the bind table nor the trigger.

"The trigger stays set" is not needed: once an activation fires, the two sides are in equal states.

## Main results

* `stepSaltFlat`: `|Pr[(oneWorld C kInit).run Y ρ ∈ S] − Pr[(saltWorld C kInit).run Y ρ ∈ S]| ≤
  2 Qm / √|OutSalt|` for every program `Y` on the world interface with
  `IsCostBounded (portCost (mainCost P)) Y Qm`, every `ρ` and every `S`, when the core is gated and
  its initial law draws the out-salt uniformly (`kInit.eval = μ.bind (uniform.map (withSalt ·))`).
  The proof is `QMachine.abs_sub_run_withInit_le` with the energy bound `mainEnergy` of
  `Oracle/Refresh.lean`, the change of variables `uniform_bind_piecewise`, and the per-activation
  coupling `handlerCoupled`.
* `senderOn_gated`, `senderOn_withSalt`, `senderOn_withSalt_phase`: the honest sender reads no
  out-cell and ignores its out-salt before flight 6.
* `w0Core`, `w0Core_gated`, `w0CoreInit_eval`: the core of `W₀`, gated.
* `W₀_eq_oneWorld`: `W₀` is the one-table side of its core, exactly.
* `stepSaltFlat_W₀`: the sanity instance, `|Pr[W₀.run Y ρ ∈ S] − Pr[(saltW₀ encS).run Y ρ ∈ S]| ≤
  2 Qm / √|OutSalt|`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Receiver.SaltFlat

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Probability

variable {P : Params}

/-! ### The family -/

variable (P) in
/-- The ports of the world interface: the party port and the routed network port. -/
abbrev RQ : Type := (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P)

variable (P) in
/-- **A classical core** of a flat world: its classical activations with the main table in hand,
the bind table, the out-salt and the trigger. -/
structure Core (K : Type) where
  /-- The classical activation `q` from the core, with the main table in hand. -/
  cstep : (q : RQ P) → P.Table → K → RSpec P q × K
  /-- The bind table that `ro bindQuery` applies. -/
  bt : K → P.BindTable
  /-- The out-salt. -/
  ζ : K → P.OutSalt
  /-- The core with its out-salt replaced. -/
  withSalt : K → P.OutSalt → K
  /-- Whether the trigger has happened. -/
  trig : K → Bool

variable (P) in
/-- The state of a flat world: a core and two tables. -/
structure FState (K : Type) where
  /-- The classical core. -/
  core : K
  /-- The current main table. -/
  cur : P.Table
  /-- The spare table, switched in on the slice of the out-salt when the trigger fires. -/
  spare : P.Table

variable {K : Type}

/-- **The conditions on a core.** -/
structure Core.Gated (C : Core P K) : Prop where
  ζ_withSalt : ∀ k n, C.ζ (C.withSalt k n) = n
  bt_withSalt : ∀ k n, C.bt (C.withSalt k n) = C.bt k
  trig_withSalt : ∀ k n, C.trig (C.withSalt k n) = C.trig k
  /-- **Read gating**: before the trigger, an activation that does not set it depends on the table
  only off the slice of the out-salt. -/
  read_gated : ∀ q T T' k, C.trig k = false → C.trig (C.cstep q T k).2 = false →
    (∀ a ∉ outSlice P (C.ζ k), T' a = T a) → C.cstep q T' k = C.cstep q T k
  /-- Whether an activation sets the trigger does not depend on the out-salt. -/
  fire_withSalt : ∀ q T k n, C.trig k = false →
    C.trig (C.cstep q T (C.withSalt k n)).2 = C.trig (C.cstep q T k).2
  /-- Before the trigger, an activation that does not set it ignores the out-salt and keeps it. -/
  step_withSalt : ∀ q T k n, C.trig k = false → C.trig (C.cstep q T k).2 = false →
    C.cstep q T (C.withSalt k n) = ((C.cstep q T k).1, C.withSalt (C.cstep q T k).2 n)

/-- **A classical activation of the flat world.** It fires when the trigger has not happened and
`C.cstep q cur` sets it: then it runs on `G cur spare ζ`, and both tables become that table. -/
def flatStep (C : Core P K) (q : RQ P) (s : FState P K) : RSpec P q × FState P K :=
  if C.trig s.core = false ∧ C.trig (C.cstep q s.cur s.core).2 = true then
    ((C.cstep q (G s.cur s.spare (C.ζ s.core)) s.core).1,
      ⟨(C.cstep q (G s.cur s.spare (C.ζ s.core)) s.core).2, G s.cur s.spare (C.ζ s.core),
        G s.cur s.spare (C.ζ s.core)⟩)
  else ((C.cstep q s.cur s.core).1, ⟨(C.cstep q s.cur s.core).2, s.cur, s.spare⟩)

/-- The coherent packet-hash query on the bind table `hb`. -/
noncomputable def bindAct (hb : P.BindTable) (s : FState P K) :
    ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .bindQuery)) (fun _ : Empty => Empty)
      OracleSpec.empty) (RoutedNetR (OTOutput P.Output) (NetR P) × FState P K) := do
  let _ ← ProbOracleComp.query
    (spec := QPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .bindQuery)) (fun _ : Empty => Empty)
      OracleSpec.empty) (.inl (bindGateOp P hb Function.Embedding.inr))
  return (.inr none, s)

/-- A network activation of the flat world. -/
noncomputable def flatNet (C : Core P K) : (q : NetQ P) → FState P K →
    ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ LN P q) (fun _ : Empty => Empty) OracleSpec.empty)
      (RoutedNetR (OTOutput P.Output) (NetR P) × FState P K)
  | .ro .mainQuery, s => do
    let _ ← ProbOracleComp.query
      (spec := QPorts ((Empty ⊕ Empty) ⊕ LN P (.ro .mainQuery)) (fun _ : Empty => Empty)
        OracleSpec.empty) (.inl (mainGateOp P s.cur Function.Embedding.inr))
    return (.inr none, s)
  | .ro .bindQuery, s => bindAct (C.bt s.core) s
  | .deliver i, s => pure (flatStep C (.inr (.inr (.deliver i))) s)
  | .read i, s => pure (flatStep C (.inr (.inr (.read i))) s)
  | .inject i m, s => pure (flatStep C (.inr (.inr (.inject i m))) s)

/-- **The flat machine** of a core, with initial law `init`. -/
noncomputable def flatMachine (C : Core P K) (init : ProbComp (FState P K)) :
    QMachine (Empty ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P) where
  State := FState P K
  init := init
  handle
    | .inl x => fun s => pure (flatStep C (.inl x) s)
    | .inr (.inl x) => fun s => pure (flatStep C (.inr (.inl x)) s)
    | .inr (.inr q) => fun s => flatNet C q s

section Worlds

variable [Nonempty P.Table]

/-- The one-table side's initial law: the core, then `T`; both tables are `T`. -/
noncomputable def initOne (kInit : ProbComp K) : ProbComp (FState P K) := do
  let k ← kInit
  let T ← ProbComp.uniform P.Table
  return ⟨k, T, T⟩

/-- The salt side's initial law: the core, then independent `T` and `U`. -/
noncomputable def initSalt (kInit : ProbComp K) : ProbComp (FState P K) := do
  let k ← kInit
  let T ← ProbComp.uniform P.Table
  let U ← ProbComp.uniform P.Table
  return ⟨k, T, U⟩

/-- **The one-table side**: the table is `T` throughout. -/
noncomputable abbrev oneWorld (C : Core P K) (kInit : ProbComp K) :=
  flatMachine C (initOne kInit)

/-- **The salt side**: the table is `T` until the trigger, and `(outSlice ζ).piecewise U T` from
the activation that fires it on. -/
noncomputable abbrev saltWorld (C : Core P K) (kInit : ProbComp K) :=
  flatMachine C (initSalt kInit)

end Worlds

/-! ### The activations -/

section Steps

variable (C : Core P K)

/-- On a state with one table, an activation runs on that table, which stays. -/
theorem flatStep_one (q : RQ P) (k : K) (V : P.Table) :
    flatStep C q ⟨k, V, V⟩ = ((C.cstep q V k).1, ⟨(C.cstep q V k).2, V, V⟩) := by
  unfold flatStep
  simp only [G, Finset.piecewise_same]
  split_ifs <;> rfl

theorem flatStep_fire (q : RQ P) (k : K) (T U : P.Table) (hk : C.trig k = false)
    (hf : C.trig (C.cstep q T k).2 = true) :
    flatStep C q ⟨k, T, U⟩ = ((C.cstep q (G T U (C.ζ k)) k).1,
      ⟨(C.cstep q (G T U (C.ζ k)) k).2, G T U (C.ζ k), G T U (C.ζ k)⟩) := by
  unfold flatStep
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hk, hf⟩)]

theorem flatStep_noFire (q : RQ P) (k : K) (T U : P.Table)
    (hf : C.trig (C.cstep q T k).2 = false) :
    flatStep C q ⟨k, T, U⟩ = ((C.cstep q T k).1, ⟨(C.cstep q T k).2, T, U⟩) := by
  unfold flatStep
  rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => by simp [hf] at h)]

end Steps

/-! ### The coupling -/

/-- The untriggered relation of the two sides: for some untriggered core `k` and tables `T`, `U`,
side A (one table) is in `(withSalt k n, G T U n, G T U n)` and side B (salt) in
`(withSalt k n, T, U)`, for every nonce `n`. -/
def RelF (C : Core P K) (a b : P.OutSalt → FState P K) : Prop :=
  ∃ k T U, C.trig k = false ∧
    ∀ n, a n = ⟨C.withSalt k n, G T U n, G T U n⟩ ∧ b n = ⟨C.withSalt k n, T, U⟩

variable {C : Core P K}

/-- **A classical activation is coupled**: either it fires on side B for every nonce, and then the
two sides are equal; or it fires for none, and then the reply is common and the states are related
again. -/
theorem flatStep_post (hC : C.Gated) (q : RQ P) {k : K} (T U : P.Table) (hk : C.trig k = false) :
    HandlerCoupled.Post (RelF C) (fun n => flatStep C q ⟨C.withSalt k n, G T U n, G T U n⟩)
      (fun n => flatStep C q ⟨C.withSalt k n, T, U⟩) := by
  have hkn : ∀ n, C.trig (C.withSalt k n) = false := fun n => (hC.trig_withSalt k n).trans hk
  cases hr : C.trig (C.cstep q T k).2 with
  | true =>
    refine Or.inr (funext fun n => ?_)
    have hf : C.trig (C.cstep q T (C.withSalt k n)).2 = true :=
      (hC.fire_withSalt q T k n hk).trans hr
    rw [flatStep_one, flatStep_fire C q _ T U (hkn n) hf, hC.ζ_withSalt]
  | false =>
    refine Or.inl ⟨⟨(C.cstep q T k).1, fun n => ?_⟩, ⟨(C.cstep q T k).2, T, U, hr, fun n => ?_⟩⟩ <;>
    · dsimp only
      have hs := hC.step_withSalt q T k n hk hr
      have hf : C.trig (C.cstep q T (C.withSalt k n)).2 = false := by
        rw [hs]; exact (hC.trig_withSalt _ n).trans hr
      have hg : C.cstep q (G T U n) (C.withSalt k n) = C.cstep q T (C.withSalt k n) :=
        hC.read_gated q T (G T U n) _ (hkn n) hf fun a ha => by
          rw [hC.ζ_withSalt] at ha
          exact Finset.piecewise_eq_of_notMem _ _ _ ha
      rw [flatStep_one, flatStep_noFire C q _ T U hf, hg, hs]
      exact ⟨rfl, rfl⟩

/-- **The activations of the flat machine are coupled** along `RelF`, with constant `2` and cost `1`
per coherent main-table query, for every initial law. -/
theorem handlerCoupled (hC : C.Gated) (init : ProbComp (FState P K)) :
    (flatMachine C init).HandlerCoupled 2 (RelF C) (mainCost P) := by
  rintro q a b ⟨k, T, U, hk, h⟩
  obtain rfl : a = fun n => ⟨C.withSalt k n, G T U n, G T U n⟩ := funext fun n => (h n).1
  obtain rfl : b = fun n => ⟨C.withSalt k n, T, U⟩ := funext fun n => (h n).2
  have hR : RelF C (fun n => ⟨C.withSalt k n, G T U n, G T U n⟩)
      (fun n => ⟨C.withSalt k n, T, U⟩) := ⟨k, T, U, hk, fun _ => ⟨rfl, rfl⟩⟩
  rcases q with x | x | q
  · exact .ret _ _ (flatStep_post hC (.inl x) T U hk)
  · exact .ret _ _ (flatStep_post hC (.inr (.inl x)) T U hk)
  · cases q with
    | deliver i => exact .ret _ _ (flatStep_post hC (.inr (.inr (.deliver i))) T U hk)
    | read i => exact .ret _ _ (flatStep_post hC (.inr (.inr (.read i))) T U hk)
    | inject i m => exact .ret _ _ (flatStep_post hC (.inr (.inr (.inject i m))) T U hk)
    | ro c =>
      cases c with
      | mainQuery =>
        exact .query (q := 0) Function.Embedding.inr (fun n => xorGate (mainFun P (G T U n)))
          (xorGate (mainFun P T))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            (⟨C.withSalt k n, G T U n, G T U n⟩ : FState P K)))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            (⟨C.withSalt k n, T, U⟩ : FState P K))) (mainEnergy T U)
          (.ret _ _ (Or.inl ⟨⟨.inr none, fun _ => ⟨rfl, rfl⟩⟩, hR⟩))
      | bindQuery =>
        show GatesCoupled 2 _ _ (fun n => bindAct (C.bt (C.withSalt k n)) _)
          (fun n => bindAct (C.bt (C.withSalt k n)) _)
        simp only [hC.bt_withSalt]
        exact .same Function.Embedding.inr (xorGate (bindFun P (C.bt k)))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            (⟨C.withSalt k n, G T U n, G T U n⟩ : FState P K)))
          (fun n _ => pure ((Sum.inr none : RoutedNetR (OTOutput P.Output) (NetR P)),
            (⟨C.withSalt k n, T, U⟩ : FState P K)))
          (.ret _ _ (Or.inl ⟨⟨.inr none, fun _ => ⟨rfl, rfl⟩⟩, hR⟩))

/-! ### The init-law swap -/

section InitLaw

variable [Nonempty P.Table] [Nonempty P.OutSalt]

variable (C) in
/-- The untriggered cores. -/
abbrev Untrig : Type := {k : K // C.trig k = false}

variable (C) in
/-- The law of `x = (k, T, U)`: the law `μ` of an untriggered core before its out-salt is drawn,
and two uniform tables. -/
noncomputable def ν (μ : PMF (Untrig C)) : PMF (Untrig C × P.Table × P.Table) :=
  μ.bind fun k => (PMF.uniformOfFintype P.Table).bind fun T =>
    (PMF.uniformOfFintype P.Table).bind fun U => PMF.pure (k, T, U)

variable (C) in
/-- Side A's state at `x = (k, T, U)` and nonce `n`. -/
def sOne (x : Untrig C × P.Table × P.Table) (n : P.OutSalt) : FState P K :=
  ⟨C.withSalt x.1.1 n, G x.2.1 x.2.2 n, G x.2.1 x.2.2 n⟩

variable (C) in
/-- Side B's state at `x = (k, T, U)` and nonce `n`. -/
def sSaltF (x : Untrig C × P.Table × P.Table) (n : P.OutSalt) : FState P K :=
  ⟨C.withSalt x.1.1 n, x.2.1, x.2.2⟩

omit [Nonempty P.Table] [Nonempty P.OutSalt] in
theorem relF_sOne (x : Untrig C × P.Table × P.Table) : RelF C (sOne C x) (sSaltF C x) :=
  ⟨x.1.1, x.2.1, x.2.2, x.1.2, fun _ => ⟨rfl, rfl⟩⟩

/-- **The salt side's initial law** draws `x = (k, T, U)`, then a uniform nonce. -/
theorem initSalt_eval (kInit : ProbComp K) (μ : PMF (Untrig C))
    (hK : kInit.eval = μ.bind fun k => (PMF.uniformOfFintype P.OutSalt).map (C.withSalt k.1)) :
    (initSalt kInit).eval = (ν C μ).bind fun x =>
      (PMF.uniformOfFintype P.OutSalt).map (sSaltF C x) := by
  simp only [initSalt, ν, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, hK,
    PMF.bind_bind, PMF.pure_bind]
  congr 1; funext k
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, sSaltF]
  rw [PMF.bind_comm]; congr 1; funext T
  rw [PMF.bind_comm]

/-- **The one-table side's initial law** draws `x = (k, T, U)`, then a uniform nonce, and starts in
`(withSalt k n, G T U n, G T U n)`: for fixed `n`, `G T U n` is uniform. -/
theorem initOne_eval (kInit : ProbComp K) (μ : PMF (Untrig C))
    (hK : kInit.eval = μ.bind fun k => (PMF.uniformOfFintype P.OutSalt).map (C.withSalt k.1)) :
    (initOne kInit).eval = (ν C μ).bind fun x =>
      (PMF.uniformOfFintype P.OutSalt).map (sOne C x) := by
  simp only [initOne, ν, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, hK,
    PMF.bind_bind, PMF.pure_bind]
  congr 1; funext k
  simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, sOne]
  conv_rhs => arg 2; ext T; rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  congr 1; funext n
  exact (uniform_bind_piecewise (outSlice P n)
    (fun V => PMF.pure (⟨C.withSalt k.1 n, V, V⟩ : FState P K))).symm

/-! ### The step -/

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
  {α : Type}

/-- **The salt step on a flat world.** For a gated core whose initial law draws the out-salt
uniformly, the one-table side and the salt side give every program `Y` on the world interface, from
every state `ρ` of its wires, probabilities within `2 Qm / √|OutSalt|` on every event, where `Qm`
bounds the coherent main-table queries of `Y`. -/
theorem stepSaltFlat (hC : C.Gated) (kInit : ProbComp K) (μ : PMF (Untrig C))
    (hK : kInit.eval = μ.bind fun k => (PMF.uniformOfFintype P.OutSalt).map (C.withSalt k.1))
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((oneWorld C kInit).run Y ρ).toOuterMeasure S).toReal -
      (((saltWorld C kInit).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * Qm / √(Fintype.card P.OutSalt) := by
  refine (QMachine.abs_sub_run_withInit_le (M := oneWorld C kInit) (handlerCoupled hC _)
    (by norm_num) Y hQ (ν C μ) (sOne C) (sSaltF C) relF_sOne (initOne kInit) (initSalt kInit)
    (initOne_eval kInit μ hK) (initSalt_eval kInit μ hK) ρ S).trans (le_of_eq ?_)
  ring

end InitLaw

/-! ### The honest sender before flight 6 -/

section Sender

/-- Whether the sender has sent flight 6. -/
def phaseDone : SPhase P → Bool
  | .done => true
  | _ => false

/-- The sender's state with its out-salt replaced. -/
def sWithSalt (s : SState P) (n : P.OutSalt) : SState P :=
  { s with coins := { s.coins with ζ := n } }

theorem packetReads_ne_out {f1 : P.Flight1} {a : P.Addr} (ha : a ∈ packetReads f1) :
    a.1 ≠ .out := by
  simp only [packetReads, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton] at ha
  rcases ha with (⟨i, rfl⟩ | rfl) | ⟨x, rfl⟩ <;> simp

theorem packetReads₂_ne_out {f1 : P.Flight1} {T : P.Table} {a : P.Addr}
    (ha : a ∈ packetReads₂ f1 T) : a.1 ≠ .out := by
  simp only [packetReads₂, Finset.mem_image, Finset.mem_univ, true_and] at ha
  obtain ⟨x, rfl⟩ := ha
  simp

theorem tagReads_ne_out {ρ : P.Seed} {a : P.Addr} (ha : a ∈ tagReads ρ) : a.1 ≠ .out := by
  simp only [tagReads, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl <;> simp

theorem tagReads₂_ne_out {c : SendCoins P} {ρ : P.Seed} {T : P.Table} {a : P.Addr}
    (ha : a ∈ tagReads₂ c ρ T) : a.1 ≠ .out := by
  simp only [tagReads₂, Finset.mem_image, Finset.mem_univ, true_and] at ha
  obtain ⟨x, rfl⟩ := ha
  simp

/-- **Read gating for the honest sender.** An activation of the sender that does not send flight 6
reads no out-cell: tables that agree on every other address give the same result. -/
theorem senderOn_gated {T T' : P.Table} (hT : ∀ a : P.Addr, a.1 ≠ .out → T' a = T a)
    (Hb : P.BindTable) (s : SState P) (m : Flight P)
    (hf : phaseDone (senderOn T Hb s m).2.phase = false) :
    senderOn T' Hb s m = senderOn T Hb s m := by
  obtain ⟨c, msgs, ph, out⟩ := s
  cases ph with
  | wait1 =>
    cases m with
    | f1 f1 =>
      have hpk : Sender.packet T' c f1 = Sender.packet T c f1 :=
        packet_congr c f1 (fun a ha => hT a (packetReads_ne_out ha))
          (fun a ha => hT a (packetReads₂_ne_out ha))
      simp only [senderOn, hpk]
    | _ => rfl
  | wait3 L =>
    cases m with
    | f3 ρ =>
      have h := tags_congr c ρ (fun a ha => hT a (tagReads_ne_out ha))
        (fun a ha => hT a (tagReads₂_ne_out ha))
      simp only [Prod.mk.injEq] at h
      simp only [senderOn, h.1, h.2]
    | _ => rfl
  | wait5 st =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none => rfl
      | some msgs => exact absurd hf (by simp [senderOn, Sender.flight6, phaseDone])
    | _ => rfl
  | done => cases m <;> rfl

/-- Whether the sender sends flight 6 does not depend on its out-salt. -/
theorem senderOn_withSalt_phase (T : P.Table) (Hb : P.BindTable) (s : SState P) (m : Flight P)
    (n : P.OutSalt) :
    (senderOn T Hb (sWithSalt s n) m).2.phase = (senderOn T Hb s m).2.phase := by
  obtain ⟨c, msgs, ph, out⟩ := s
  cases ph <;> cases m <;> (cases msgs) <;> rfl

/-- **Salt blindness of the honest sender.** An activation of the sender that does not send flight 6
ignores the out-salt and keeps it. -/
theorem senderOn_withSalt (T : P.Table) (Hb : P.BindTable) (s : SState P) (m : Flight P)
    (n : P.OutSalt) (hf : phaseDone (senderOn T Hb s m).2.phase = false) :
    senderOn T Hb (sWithSalt s n) m = ((senderOn T Hb s m).1, sWithSalt (senderOn T Hb s m).2 n) :=
        by
  obtain ⟨c, msgs, ph, out⟩ := s
  cases ph with
  | wait5 st =>
    cases m with
    | f5 f5 =>
      cases msgs with
      | none => rfl
      | some msgs => exact absurd hf (by simp [senderOn, Sender.flight6, phaseDone])
    | _ => rfl
  | _ => cases m <;> rfl

/-- The sender's input ignores the out-salt and keeps it. -/
theorem senderInput_withSalt (x : BatchInput P) (s : SState P) (n : P.OutSalt) :
    senderInput x (sWithSalt s n) = ((senderInput x s).1, sWithSalt (senderInput x s).2 n) := by
  obtain ⟨c, msgs, ph, out⟩ := s
  cases x <;> cases msgs <;> rfl

/-- The sender's input does not change its phase. -/
theorem senderInput_phase (x : BatchInput P) (s : SState P) :
    (senderInput x s).2.phase = s.phase := by
  obtain ⟨c, msgs, ph, out⟩ := s
  cases x <;> cases msgs <;> rfl

end Sender

/-! ### The core of `W₀` -/

section W0

variable (P) in
/-- The classical core of `W₀`: everything but the main table. -/
structure W0Core : Type where
  /-- The honest sender, with its coins. -/
  snd : SState P
  /-- The packet hash. -/
  Hb : P.BindTable
  /-- The corrupted receiver's last injected flight. -/
  rOut : Option (Flight P)

/-- `W₀`'s state with the core `k` and the main table `T`. -/
def toW0 (T : P.Table) (k : W0Core P) : W0State P := ⟨k.snd, T, k.Hb, k.rOut⟩

/-- The core of a state of `W₀`. -/
def ofW0 (s : W0State P) : W0Core P := ⟨s.snd, s.Hb, s.rOut⟩

/-- The classical activations of `W₀`'s sender with the main table `T` passed explicitly: `W₀`'s
`w0Input` and `w0NetC` on the state `toW0 T k`. -/
def w0Step : (q : RQ P) → P.Table → W0Core P → RSpec P q × W0Core P
  | .inl (i, x), T, k => Prod.map id ofW0 (w0Input i x (toW0 T k))
  | .inr (.inl _), _, k => (.inl none, k)
  | .inr (.inr q), T, k => Prod.map .inr ofW0 (w0NetC q (toW0 T k))

variable (P) in
/-- **The core of `W₀`.** The trigger is the sender's flight 6; the out-salt is its coin `ζ`. -/
def w0Core : Core P (W0Core P) where
  cstep := w0Step
  bt k := k.Hb
  ζ k := k.snd.coins.ζ
  withSalt k n := ⟨sWithSalt k.snd n, k.Hb, k.rOut⟩
  trig k := phaseDone k.snd.phase

/-- The sender's activations of `W₀` with the main table in hand. -/
theorem w0Step_deliver0 (T : P.Table) (k : W0Core P) (m : Flight P) (h : k.rOut = some m) :
    w0Step (.inr (.inr (.deliver 0))) T k =
      (Sum.inr (senderOn T k.Hb k.snd m).1, ⟨(senderOn T k.Hb k.snd m).2, k.Hb, k.rOut⟩) := by
  obtain ⟨snd, Hb, r⟩ := k
  subst h
  rfl

theorem w0Step_inject1 (T : P.Table) (k : W0Core P) (m : Flight P) :
    w0Step (.inr (.inr (.inject 1 m))) T k =
      (Sum.inr (senderOn T k.Hb k.snd m).1, ⟨(senderOn T k.Hb k.snd m).2, k.Hb, some m⟩) := rfl

theorem w0Step_input0 (T : P.Table) (k : W0Core P) (x : BatchInput P) :
    w0Step (.inl (0, x)) T k =
      ((senderInput x k.snd).1, ⟨(senderInput x k.snd).2, k.Hb, k.rOut⟩) := rfl

/-- **Read gating for `W₀`'s core.** -/
theorem w0_read_gated (q : RQ P) (T T' : P.Table) (k : W0Core P)
    (hf : phaseDone (w0Step q T k).2.snd.phase = false)
    (hT : ∀ a : P.Addr, a.1 ≠ .out → T' a = T a) : w0Step q T' k = w0Step q T k := by
  rcases q with ⟨i, x⟩ | x | (i | i | ⟨i, m⟩ | q)
  · rcases fin_two_cases i with rfl | rfl <;> rfl
  · rfl
  · rcases fin_two_cases i with rfl | rfl
    · cases h : k.rOut with
      | none => obtain ⟨snd, Hb, r⟩ := k; dsimp only at h; subst h; rfl
      | some m =>
        rw [w0Step_deliver0 T k m h] at hf
        rw [w0Step_deliver0 T k m h, w0Step_deliver0 T' k m h,
          senderOn_gated hT k.Hb k.snd m hf]
    · rfl
  · rfl
  · rcases fin_two_cases i with rfl | rfl
    · rfl
    · rw [w0Step_inject1] at hf
      rw [w0Step_inject1, w0Step_inject1, senderOn_gated hT k.Hb k.snd m hf]
  · rfl

/-- Whether an activation of `W₀`'s core sends flight 6 does not depend on the out-salt. -/
theorem w0_fire_withSalt (q : RQ P) (T : P.Table) (k : W0Core P) (n : P.OutSalt) :
    phaseDone (w0Step q T ((w0Core P).withSalt k n)).2.snd.phase =
      phaseDone (w0Step q T k).2.snd.phase := by
  rcases q with ⟨i, x⟩ | x | (i | i | ⟨i, m⟩ | q)
  · rcases fin_two_cases i with rfl | rfl
    · rw [w0Step_input0, w0Step_input0]
      simp only [w0Core, senderInput_phase]
      rfl
    · rfl
  · rfl
  · rcases fin_two_cases i with rfl | rfl
    · cases h : k.rOut with
      | none => obtain ⟨snd, Hb, r⟩ := k; dsimp only at h; subst h; rfl
      | some m =>
        rw [w0Step_deliver0 T k m h, w0Step_deliver0 T ((w0Core P).withSalt k n) m h]
        exact congrArg phaseDone (senderOn_withSalt_phase T k.Hb k.snd m n)
    · rfl
  · rfl
  · rcases fin_two_cases i with rfl | rfl
    · rfl
    · rw [w0Step_inject1, w0Step_inject1]
      exact congrArg phaseDone (senderOn_withSalt_phase T k.Hb k.snd m n)
  · rfl

/-- An activation of `W₀`'s core that does not send flight 6 ignores the out-salt and keeps it. -/
theorem w0_step_withSalt (q : RQ P) (T : P.Table) (k : W0Core P) (n : P.OutSalt)
    (hf : phaseDone (w0Step q T k).2.snd.phase = false) :
    w0Step q T ((w0Core P).withSalt k n) =
      ((w0Step q T k).1, (w0Core P).withSalt (w0Step q T k).2 n) := by
  rcases q with ⟨i, x⟩ | x | (i | i | ⟨i, m⟩ | q)
  · rcases fin_two_cases i with rfl | rfl
    · rw [w0Step_input0, w0Step_input0]
      simp only [w0Core, senderInput_withSalt]
    · rfl
  · rfl
  · rcases fin_two_cases i with rfl | rfl
    · cases h : k.rOut with
      | none => obtain ⟨snd, Hb, r⟩ := k; dsimp only at h; subst h; rfl
      | some m =>
        rw [w0Step_deliver0 T k m h] at hf
        rw [w0Step_deliver0 T k m h, w0Step_deliver0 T ((w0Core P).withSalt k n) m h]
        simp only [w0Core, senderOn_withSalt T k.Hb k.snd m n hf]
    · rfl
  · rfl
  · rcases fin_two_cases i with rfl | rfl
    · rfl
    · rw [w0Step_inject1] at hf
      rw [w0Step_inject1, w0Step_inject1]
      simp only [w0Core, senderOn_withSalt T k.Hb k.snd m n hf]
  · rfl

/-- **`W₀`'s core is gated.** -/
theorem w0Core_gated : (w0Core P).Gated where
  ζ_withSalt _ _ := rfl
  bt_withSalt _ _ := rfl
  trig_withSalt _ _ := rfl
  read_gated q T T' k _ hf hT := w0_read_gated q T T' k hf fun a ha =>
    hT a fun h => ha (dom_eq_out_of_mem_outSlice h)
  fire_withSalt q T k n _ := w0_fire_withSalt q T k n
  step_withSalt q T k n _ hf := w0_step_withSalt q T k n hf

end W0

/-! ### The sanity instance: the salt step on `W₀` -/

section Sanity

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt]

variable (P) in
/-- The initial law of `W₀`'s core: the packet hash, then the sender's coins. -/
noncomputable def w0CoreInit (encS : ProbComp P.EncCoins) : ProbComp (W0Core P) := do
  let Hb ← ProbComp.uniform P.BindTable
  let sc ← sendCoinsS P encS
  return ⟨SState.init sc, Hb, none⟩

variable (P) in
/-- The same law, as an untriggered core: the sender starts before flight 1. -/
noncomputable def w0CoreInitU (encS : ProbComp P.EncCoins) : ProbComp (Untrig (w0Core P)) := do
  let Hb ← ProbComp.uniform P.BindTable
  let sc ← sendCoinsS P encS
  return ⟨⟨SState.init sc, Hb, none⟩, rfl⟩

omit [Nonempty P.Table] in
/-- The sender's out-salt is a uniform coin drawn independently of the others: redrawing it keeps
the law of the coins. -/
theorem sendCoinsS_withSalt (encS : ProbComp P.EncCoins) :
    ((sendCoinsS P encS).eval.bind fun sc =>
      (PMF.uniformOfFintype P.OutSalt).map fun n => { sc with ζ := n }) = (sendCoinsS P encS).eval
          := by
  simp only [sendCoinsS, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.map, Function.comp_def, PMF.bind_const]

omit [Nonempty P.Table] in
/-- **The initial law of `W₀`'s core draws its out-salt uniformly.** -/
theorem w0CoreInit_eval (encS : ProbComp P.EncCoins) :
    (w0CoreInit P encS).eval = (w0CoreInitU P encS).eval.bind fun k =>
      (PMF.uniformOfFintype P.OutSalt).map ((w0Core P).withSalt k.1) := by
  simp only [w0CoreInit, w0CoreInitU, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  congr 1; funext Hb
  conv_lhs => rw [← sendCoinsS_withSalt encS]
  simp only [PMF.bind_bind, PMF.map, Function.comp_def, PMF.pure_bind]
  rfl

/-- The state of the one-table side that a state of `W₀` stands for. -/
def w0ToF (s : W0State P) : FState P (W0Core P) := ⟨ofW0 s, s.T, s.T⟩

omit [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset]
  [Nonempty P.OutSalt] in
theorem w0Input_T (i : Fin 2) (x : BatchInput P) (s : W0State P) : (w0Input i x s).2.T = s.T := by
  rcases fin_two_cases i with rfl | rfl <;> rfl

omit [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset]
  [Nonempty P.OutSalt] in
theorem w0NetC_T (q : NetQ P) (s : W0State P) : (w0NetC q s).2.T = s.T := by
  obtain ⟨snd, T, Hb, r⟩ := s
  rcases q with i | i | ⟨i, m⟩ | q
  · rcases fin_two_cases i with rfl | rfl
    · cases r <;> rfl
    · rfl
  · rfl
  · rcases fin_two_cases i with rfl | rfl <;> rfl
  · rfl

/-- The initial laws: `W₀`'s, mapped by `w0ToF`, is the one-table side's. -/
theorem w0_init_eq (encS : ProbComp P.EncCoins) :
    (oneWorld (w0Core P) (w0CoreInit P encS)).init.eval = (W₀ P encS).init.eval.map w0ToF := by
  simp only [oneWorld, flatMachine, initOne, w0CoreInit, W₀, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
    PMF.pure_map]
  rw [PMF.bind_comm (PMF.uniformOfFintype P.Table)]
  congr 1; funext Hb
  rw [PMF.bind_comm (PMF.uniformOfFintype P.Table)]
  rfl

/-- The activations: `W₀`'s, with its state mapped by `w0ToF`, is the one-table side's. -/
theorem w0_handle_eq (encS : ProbComp P.EncCoins) (q : RQ P) (s : W0State P) :
    (fun x => (x.1, w0ToF x.2)) <$> ((W₀ P encS).handle q).run s =
      ((oneWorld (w0Core P) (w0CoreInit P encS)).handle q).run (w0ToF s) := by
  rcases q with ⟨i, x⟩ | x | (i | i | ⟨i, m⟩ | (_ | _))
  · rw [show ((W₀ P encS).handle (.inl (i, x))).run s = pure (w0Input i x s) from rfl]
    refine (map_pure _ _).trans ?_
    show _ = pure (flatStep (w0Core P) (.inl (i, x)) ⟨ofW0 s, s.T, s.T⟩)
    rw [flatStep_one, w0ToF, w0Input_T]
    rfl
  · rw [show ((W₀ P encS).handle (.inr (.inl x))).run s = pure (.inl none, s) from rfl]
    refine (map_pure _ _).trans ?_
    show _ = pure (flatStep (w0Core P) (.inr (.inl x)) ⟨ofW0 s, s.T, s.T⟩)
    rw [flatStep_one]
    rfl
  · rw [show ((W₀ P encS).handle (.inr (.inr (.deliver i)))).run s =
      pure (Prod.map .inr id (w0NetC (.deliver i) s)) from rfl]
    refine (map_pure _ _).trans ?_
    show pure ((Prod.map .inr id (w0NetC (.deliver i) s)).1, w0ToF (w0NetC (.deliver i) s).2) =
      pure (flatStep (w0Core P) (.inr (.inr (.deliver i))) ⟨ofW0 s, s.T, s.T⟩)
    rw [flatStep_one, w0ToF, w0NetC_T]
    rfl
  · rw [show ((W₀ P encS).handle (.inr (.inr (.read i)))).run s =
      pure (Prod.map .inr id (w0NetC (.read i) s)) from rfl]
    refine (map_pure _ _).trans ?_
    show pure ((Prod.map .inr id (w0NetC (.read i) s)).1, w0ToF (w0NetC (.read i) s).2) =
      pure (flatStep (w0Core P) (.inr (.inr (.read i))) ⟨ofW0 s, s.T, s.T⟩)
    rw [flatStep_one, w0ToF, w0NetC_T]
    rfl
  · rw [show ((W₀ P encS).handle (.inr (.inr (.inject i m)))).run s =
      pure (Prod.map .inr id (w0NetC (.inject i m) s)) from rfl]
    refine (map_pure _ _).trans ?_
    show pure ((Prod.map .inr id (w0NetC (.inject i m) s)).1, w0ToF (w0NetC (.inject i m) s).2) =
      pure (flatStep (w0Core P) (.inr (.inr (.inject i m))) ⟨ofW0 s, s.T, s.T⟩)
    rw [flatStep_one, w0ToF, w0NetC_T]
    rfl
  · rfl
  · rfl

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

variable (P) in
/-- **`W₀` is the one-table side of its core**, for every program on the world interface and every
state of its wires. -/
theorem W₀_eq_oneWorld (encS : ProbComp P.EncCoins)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (W₀ P encS).run Y ρ = (oneWorld (w0Core P) (w0CoreInit P encS)).run Y ρ :=
  QMachine.run_eq_of_map _ _ w0ToF (w0_init_eq encS) (w0_handle_eq encS) Y ρ

variable (P) in
/-- The salt side of `W₀`: the table is `T` until the sender's flight 6, and
`(outSlice ζ).piecewise U T` from that activation on. -/
noncomputable abbrev saltW₀ (encS : ProbComp P.EncCoins) :=
  saltWorld (w0Core P) (w0CoreInit P encS)

/-- **The sanity instance**: the salt step on `W₀`. -/
theorem stepSaltFlat_W₀ (encS : ProbComp P.EncCoins)
    (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) {Qm : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (mainCost P)) Y Qm)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((W₀ P encS).run Y ρ).toOuterMeasure S).toReal -
      (((saltW₀ P encS).run Y ρ).toOuterMeasure S).toReal| ≤
      2 * Qm / √(Fintype.card P.OutSalt) := by
  rw [W₀_eq_oneWorld P encS Y ρ]
  exact stepSaltFlat w0Core_gated (w0CoreInit P encS) (w0CoreInitU P encS).eval
    (w0CoreInit_eval encS) Y hQ ρ S

end Sanity

end EchoOT.BatchOTq.Receiver.SaltFlat
