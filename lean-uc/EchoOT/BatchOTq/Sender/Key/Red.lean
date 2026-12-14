module

public import EchoOT.BatchOTq.Sender.Statement
public import EchoOT.BatchOTq.Sender.Outer
public import EchoOT.BatchOT.Sender.Proofs.Lattice
public import EchoOT.BatchOTq.Receiver.Sim
public import EchoOT.BatchOTq.Common.Comp

/-!
# The reduction `R0` of step 3 to the 169-key game

`R0 P keyS scfg : SenderRed P Empty` is a flat machine that imports exactly the key game's port
(`KeySpec P`) and exports the routed interface of `batchOT` (`RLend P`, `RSpec P`), as
`QReduction.machine` requires (plan D4).

* **State** (`RState`): before its first activation, the coins of `SFlat`'s initial state except
  the opposite keys (`Pre`: the packet hash `Hb`, the unprogrammed table `T₀`, the slice `v`, the
  nonce `n`, the raw choice `b`, the key coins `k` of both branches, the seed `ρ`, the output-map
  seed `ab`); afterwards, `SFlat`'s state (`Core P × P.BindTable`).
* **The challenge.** `init` cannot call an import, so `R0` fetches the challenge `(Aᵢ, Pᵢ)ᵢ` at its
  first activation of any port. It then writes `Aᵢ` as the row setup of `T₀` (`withSetup`) and
  builds the core of hybrid 2 on it, with the challenge keys `Pᵢ` as the opposite keys (`build`):
  the four cells of every row are programmed with the honest key of branch `bᵢ` and `Pᵢ` on the
  other branch.
* **Handlers.** Every activation, the first included, is `flatCore` at the knobs of hybrids 2 and 3
  (`HybCfg.h2.knobs`: the honest back end, no consistency requirement), run on the flat state; the
  program is lifted to `R0`'s ports by `liftCall` (`liftFlat`), which renames its wires and has no
  port to forward. No handler code is copied.

## Main definitions

* `Pre`, `RState`, `build`, `flatOf`, `regEmb`, `liftCall`, `liftFlat`, `R0`.

## Main results

* `R0_comp_handle`: an activation of `R0` composed with a key world `keyWorld P law` is `flatCore`
  on `flatOf r ch`, the key world's state (the challenge `ch`) unchanged.
* `R0_isBounded`: if `keyS` makes at most `c` calls, `R0` makes at most
  `Fintype.card (P.Row × ZMod 2) * c + 7` calls in its initial sampler and at most `4` per
  activation (the challenge, then a flat activation of at most `3`: `flatCore_isQueryBounded`,
  with `netStepC_isQueryBounded`, `recvStep_isQueryBounded`, `decision_isQueryBounded` for any
  knobs).
-/

@[expose] public section

namespace EchoOT.BatchOTq.Sender.Key

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOT.CorruptSender EchoOT.BatchOTq.Sender
  Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable (P : Params)

/-! ### State -/

/-- The reduction's coins, drawn at `init`: those of `SFlat`'s initial state except the opposite
keys. -/
structure Pre : Type where
  /-- The packet hash. -/
  Hb : P.BindTable
  /-- The initial table, before its row setup is overwritten by the challenge. -/
  T₀ : P.Table
  /-- The fresh slice of the refresh. -/
  v : P.Table
  /-- The flight-1 nonce. -/
  n : FirstNonce P
  /-- The raw choice. -/
  b : P.Row → ZMod 2
  /-- The key coins of both branches. -/
  k : P.Row × ZMod 2 → P.KeyCoins
  /-- The check seed. -/
  ρ : P.Seed
  /-- The output-map seed. -/
  ab : P.OutSeed

/-- The reduction's state: its coins before the challenge is fetched, the flat state after. -/
inductive RState : Type
  /-- No activation yet; the challenge is not fetched. -/
  | pending (d : Pre P)
  /-- The flat state of hybrids 2 and 3. -/
  | running (s : Core P × P.BindTable)

variable {P}

/-- **The flat state built on the challenge** `ch = (Aᵢ, Pᵢ)ᵢ`: hybrid 2's core (`coreOf HybCfg.h2`)
on the table `T₀` with row setup `A`, the opposite keys `P`, and the reduction's other coins. -/
def build (d : Pre P) (ch : Lattice.Challenge P) : Core P × P.BindTable :=
  (coreOf HybCfg.h2 ⟨withSetup d.T₀ (fun i => (ch i).1), d.v, d.n, d.b, d.k, fun i => (ch i).2,
    d.ρ, d.ab⟩, d.Hb)

/-- The flat state of a reduction state, given the challenge. -/
def flatOf : RState P → Lattice.Challenge P → Core P × P.BindTable
  | .pending d, ch => build d ch
  | .running s, _ => s

/-! ### Lifting `flatCore` to the reduction's ports -/

/-- The wires of a flat activation, `(Empty ⊕ Empty) ⊕ L`, among the reduction's, `Empty ⊕ L`. -/
def regEmb (L : Type) : (Empty ⊕ Empty) ⊕ L ↪ Empty ⊕ L where
  toFun
    | .inl (.inl e) => e.elim
    | .inl (.inr e) => e.elim
    | .inr l => .inr l
  inj' := by
    rintro ((e | e) | l) ((e' | e') | l') h <;>
      first | exact e.elim | exact e'.elim | exact congrArg Sum.inr (Sum.inr.inj h)

variable (P) in
/-- A call of a flat activation, made by the reduction: a device operation on the renamed wires.
A flat activation has no port. -/
def liftCall {L : Type} :
    (x : QOp ((Empty ⊕ Empty) ⊕ L) ⊕ (Σ g : Empty, (fun _ : Empty => Empty) g ↪
      (Empty ⊕ Empty) ⊕ L)) →
    ProbOracleComp (QPorts (Empty ⊕ L) (fun _ : KeyQ => Empty) (KeySpec P))
      ((QPorts ((Empty ⊕ Empty) ⊕ L) (fun _ : Empty => Empty) OracleSpec.empty) x)
  | .inl op => ProbOracleComp.query
      (spec := QPorts (Empty ⊕ L) (fun _ : KeyQ => Empty) (KeySpec P)) (.inl (op.map (regEmb L)))
  | .inr ⟨g, _⟩ => g.elim

variable (P) in
/-- A flat program, run by the reduction. -/
def liftFlat {L α : Type}
    (p : ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ L) (fun _ : Empty => Empty) OracleSpec.empty) α)
        :
    ProbOracleComp (QPorts (Empty ⊕ L) (fun _ : KeyQ => Empty) (KeySpec P)) α :=
  ProbOracleComp.simulate (liftCall P) p

/-! ### The machine -/

section Machine

variable [Nonempty P.RowPub] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

variable (P) in
/-- The reduction's initial sampler: its coins, in the order of `drawAll` without `K`, after the
packet hash. -/
noncomputable def initR (keyS : ProbComp P.KeyCoins) : ProbComp (RState P) := do
  let Hb ← ProbComp.uniform P.BindTable
  let T₀ ← ProbComp.uniform P.Table
  let v ← ProbComp.uniform P.Table
  let n ← ProbComp.uniform (FirstNonce P)
  let b ← ProbComp.uniform (P.Row → ZMod 2)
  let k ← samplePi keyS
  let ρ ← ProbComp.uniform P.Seed
  let ab ← ProbComp.uniform P.OutSeed
  return .pending ⟨Hb, T₀, v, n, b, k, ρ, ab⟩

/-- One activation of `flatCore` at the knobs of hybrids 2 and 3, run by the reduction. -/
noncomputable def runFlat (scfg : SimConfig P) (q : RIdx P) (s : Core P × P.BindTable) :
    ProbOracleComp (QPorts (Empty ⊕ RLend P q) (fun _ : KeyQ => Empty) (KeySpec P))
      (RSpec P q × RState P) :=
  (fun x => (x.1, RState.running x.2)) <$> liftFlat P ((flatCore P scfg HybCfg.h2.knobs q).run s)

variable (P) in
/-- **The reduction of step 3.** At its first activation it fetches the challenge and builds the
flat state of hybrid 2 on it (`build`); every activation is `flatCore` at the knobs of hybrids 2 and
3 on the flat state. -/
noncomputable def R0 (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) : SenderRed P Empty where
  State := RState P
  init := initR P keyS
  handle q := fun r =>
    match r with
    | .pending d => liftC (V := Empty ⊕ RLend P q) (L := fun _ : KeyQ => Empty) (Q := KeySpec P)
        KeyQ.challenge >>= fun ch => runFlat scfg q (build d ch)
    | .running s => runFlat scfg q s

end Machine

/-! ### The reduction composed with a key world -/

section Comp

/-- The renamed wires of a flat activation, placed in the reduction composed with a key world, are
its own. -/
theorem wires_regEmb (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) {L : Type} {k : ℕ}
    (w : Fin k ↪ (Empty ⊕ Empty) ⊕ L) :
    (w.trans (regEmb L)).trans ((compWires (OA := Empty) (OP := (keyWorld P law).O κ)
        (L := L)).trans (Function.Embedding.refl ((Empty ⊕ Empty) ⊕ L))) = w := by
  ext i
  simp only [Function.Embedding.trans_apply]
  rcases h : w i with (e | e) | l
  · exact e.elim
  · exact e.elim
  · rfl

variable (P) in
/-- The key world `keyWorld P law` placed below one activation of the reduction, in the
composition by itself, with the interfaces written as the reduction sees them. -/
noncomputable abbrev keyBelow (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) (L : Type) :
    Machine (QPorts ((Empty ⊕ Empty) ⊕ L) (fun _ : Empty => Empty) OracleSpec.empty)
      (QPorts (Empty ⊕ L) (fun _ : KeyQ => Empty) (KeySpec P)) :=
  ((keyWorld P law) κ).below Empty (Function.Embedding.refl ((Empty ⊕ Empty) ⊕ L))

/-- **A flat program run by the reduction in front of a key world** is the program, the key
world's state unchanged. -/
theorem runFrom_liftFlat (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) {L α : Type}
    (p : ProbOracleComp (QPorts ((Empty ⊕ Empty) ⊕ L) (fun _ : Empty => Empty) OracleSpec.empty) α)
    (ch : Lattice.Challenge P) :
    (keyBelow P law κ L).runFrom (liftFlat P p) ch = (fun a => (a, ch)) <$> p := by
  induction p using ProbOracleComp.induction with
  | pure a => rfl
  | sample_bind n cont ih =>
    simp only [liftFlat] at ih ⊢
    rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    erw [Machine.runFrom_bind, Machine.runFrom_sample, bind_map_left]
    simp only [ih, map_bind]
    rfl
  | query_bind q cont ih =>
    rcases q with ⟨k, w, act⟩ | ⟨g, _⟩
    · simp only [liftFlat] at ih ⊢
      rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
      erw [Machine.runFrom_bind, Machine.runFrom_query, QMachine.below_handle_inl]
      simp only [QOp.map]
      erw [wires_regEmb law κ w, bind_map_left]
      simp only [ih, map_bind]
      rfl
    · exact g.elim

variable (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) [Nonempty P.Table] [Nonempty P.Seed]
  [Nonempty P.OutSeed]

/-- **The closed form**: an activation of `R0` composed with a key world, from the reduction state
`r` and the challenge `ch`, is `flatCore` at the knobs of hybrids 2 and 3 on the flat state
`flatOf r ch`; the reduction is then running and the key world's state is unchanged. -/
theorem R0_comp_handle (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) (q : RIdx P) (r : RState P)
    (ch : Lattice.Challenge P) :
    (((R0 P keyS scfg).comp ((keyWorld P law) κ)).handle q).run (r, ch) =
      (fun x => (x.1, (RState.running x.2, ch))) <$>
        (flatCore P scfg HybCfg.h2.knobs q).run (flatOf r ch) := by
  rw [QMachine.comp_handle_run_below]
  have hrun : ∀ s : Core P × P.BindTable,
      Equiv.prodAssoc (RSpec P q) (RState P) (Lattice.Challenge P) <$>
          (keyBelow P law κ (RLend P q)).runFrom (runFlat scfg q s) ch =
        (fun x => (x.1, (RState.running x.2, ch))) <$>
          (flatCore P scfg HybCfg.h2.knobs q).run s := by
    intro s
    unfold runFlat
    erw [Machine.runFrom_map, runFrom_liftFlat, map_map_map]
    rfl
  cases r with
  | running s => exact hrun s
  | pending d =>
    change Equiv.prodAssoc (RSpec P q) (RState P) (Lattice.Challenge P) <$>
      (keyBelow P law κ (RLend P q)).runFrom (liftC KeyQ.challenge >>= fun ch' =>
          runFlat scfg q (build d ch')) ch = _
    erw [Machine.runFrom_bind, Machine.runFrom_query, QMachine.below_handle_inr]
    exact hrun (build d ch)

end Comp

/-! ### The call budget -/

section Budget

open OracleComp (IsQueryBounded IsCostBounded)

/-- The fresh slice is at most one call. -/
theorem drawSlice_isQueryBounded [Nonempty P.Table] (v : VSlot P) :
    IsQueryBounded (drawSlice v) 1 := by
  cases v with
  | off => exact .pure _ _
  | eager v => exact .pure _ _
  | lazy =>
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (uniform_isQueryBounded _)

/-- Flight 3 is at most one call. -/
theorem front3_isQueryBounded [Nonempty P.Table] (c : Core P) (h : P.Flight2)
    (e : Option P.Packet) : IsQueryBounded (front3 c h e) 1 :=
  ((drawSlice_isQueryBounded _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega)

/-- The simulator's back end is at most one call. -/
theorem simDecide_isQueryBounded (scfg : SimConfig P) (c₁ : Core P) (s : SimCoins P)
    (consistent : Bool) (h : P.Flight2) (f4 : P.Flight4) (y : BitVec P.wb) :
    IsQueryBounded (simDecide scfg c₁ s consistent h f4 y) 1 := by
  unfold simDecide
  split
  · exact ((uniform_isQueryBounded _).bind fun _ => IsCostBounded.pure _ 0).mono
      (by omega)
  · exact .pure _ _

/-- The decision is at most three calls, with any knobs. -/
theorem decision_isQueryBounded [Nonempty P.OutSeed] (scfg : SimConfig P) (kn : Knobs)
    (c : Core P) (h : P.Flight2) (f4 : P.Flight4) (σ : P.Choice) (y : BitVec P.wb) :
    IsQueryBounded (decision scfg kn c h f4 σ y) 3 := by
  refine (drawOpt_isQueryBounded _).bind (m := 2) fun b => ?_
  refine (drawOpt_isQueryBounded _).bind (m := 1) fun ab => ?_
  dsimp only
  split
  · exact .pure _ _
  · exact simDecide_isQueryBounded _ _ _ _ _ _ _
  · split
    · exact simDecide_isQueryBounded _ _ _ _ _ _ _
    · exact .pure _ _

/-- A receiver step is at most three calls. -/
theorem recvStep_isQueryBounded [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)
    (kn : Knobs) (c : Core P) (m : Flight P) (a : HAns P) :
    IsQueryBounded (recvStep scfg kn c m a) 3 := by
  unfold recvStep
  split
  · exact (front3_isQueryBounded _ _ _).mono (by omega)
  · split
    · exact decision_isQueryBounded _ _ _ _ _ _ _
    · exact .pure _ _
  · split <;> exact .pure _ _
  · exact .pure _ _

/-- A classical network activation is at most three calls. -/
theorem netStepC_isQueryBounded [Nonempty P.Table] [Nonempty P.OutSeed] (scfg : SimConfig P)
    (kn : Knobs) (c : Core P) (q : NetQ P) (a : HAns P) :
    IsQueryBounded (netStepC scfg kn c q a) 3 := by
  cases q with
  | deliver i =>
    simp only [netStepC]
    split
    · split
      · exact .pure _ _
      · split
        · exact recvStep_isQueryBounded _ _ _ _ _
        · exact .pure _ _
    · exact .pure _ _
  | read i => exact .pure _ _
  | inject i m =>
    simp only [netStepC]
    split
    · exact recvStep_isQueryBounded _ _ _ _ _
    · exact .pure _ _
  | ro c => exact .pure _ _

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

omit [Nonempty P.Seed] in
/-- An activation of `flatCore` is at most three calls. -/
theorem flatCore_isQueryBounded (scfg : SimConfig P) (kn : Knobs) (q : RIdx P)
    (s : Core P × P.BindTable) : IsQueryBounded ((flatCore P scfg kn q).run s) 3 := by
  rcases q with ⟨i, x⟩ | _ | q
  · exact .pure _ _
  · exact .pure _ _
  · cases q with
    | ro c =>
      cases c <;>
        exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
    | deliver i =>
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isQueryBounded_sample (netStepC_isQueryBounded _ _ _ _ _))
    | read i =>
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isQueryBounded_sample (netStepC_isQueryBounded _ _ _ _ _))
    | inject i m =>
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isQueryBounded_sample (netStepC_isQueryBounded _ _ _ _ _))

omit [Nonempty P.Seed] in
/-- A flat activation, run by the reduction, is at most three calls. -/
theorem runFlat_isQueryBounded (scfg : SimConfig P) (q : RIdx P) (s : Core P × P.BindTable) :
    IsQueryBounded (runFlat scfg q s) 3 := by
  have hl : ∀ x, IsQueryBounded (liftCall P (L := RLend P q) x) 1 := by
    rintro (op | ⟨g, _⟩)
    · exact IsCostBounded.query _
    · exact g.elim
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isQueryBounded_simulate_withSamples hl (flatCore_isQueryBounded scfg _ q s))

variable (P) in
/-- **The reduction's budget**: if `keyS` makes at most `c` calls, `R0` makes at most
`Fintype.card (P.Row × ZMod 2) * c + 7` calls in its initial sampler and at most `4` in every
activation (the challenge, then a flat activation). -/
theorem R0_isBounded (keyS : ProbComp P.KeyCoins) (scfg : SimConfig P) {c : ℕ}
    (hc : IsQueryBounded keyS c) :
    (R0 P keyS scfg).IsBounded (Fintype.card (P.Row × ZMod 2) * c + 7) := by
  have u := uniform_isQueryBounded
  have hk := samplePi_isQueryBounded (ι := P.Row × ZMod 2) hc
  refine ⟨((u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ =>
      (u _).bind fun _ => hk.bind fun _ => (u _).bind fun _ => (u _).bind fun _ =>
      IsCostBounded.pure _ 0).mono (by omega), fun q r => ?_⟩
  cases r with
  | pending d =>
    have h4 : IsQueryBounded (liftC (V := Empty ⊕ RLend P q) (L := fun _ : KeyQ => Empty)
        (Q := KeySpec P) KeyQ.challenge >>= fun ch => runFlat scfg q (build d ch)) 4 :=
      (IsCostBounded.query _).bind (m := 3) fun ch => runFlat_isQueryBounded scfg q (build d ch)
    exact h4.mono (by omega)
  | running s => exact (runFlat_isQueryBounded scfg q s).mono (by omega)

end Budget

end EchoOT.BatchOTq.Sender.Key
