module

public import EchoOT.BatchOTq.Passive.Outer
public import EchoOT.BatchOTq.Sender.Key.Red

/-!
# The reduction `R0P` of the passive lattice step (step 2) to the 169-key game

`R0P P encS keyS H : Sender.SenderRed P Empty` is a flat machine that imports exactly the key game's
port (`KeySpec P`) and exports the routed interface of `batchOT` (`RLend P`, `RSpec P`), with
register exactly `Empty`, as the sender's `R0` (audit B2).

* **State** (`RState`): before its first activation, the draws of `POuter`'s initial law (`Draws`,
  drawn by `drawAll`, as every hybrid draws them); afterwards, a state of `POuter₀` (`PSt P`).
* **The challenge.** `init` cannot call an import, so `R0P` fetches the challenge `(Aᵢ, Pᵢ)ᵢ` at its
  first activation of any port. It then writes `Aᵢ` as the row setup of the table `T₀` of the draws
  (`withSetup`), puts the challenge key `Pᵢ` on branch `bᵢ` of row `i` and keeps the uniform key
  `K i a` of the draws on the other branch (`selKeys`), and computes the eager state of `PCfg.h2`
  (uniform keys) on these draws (`build`). So the prescribed cells of row `i` hold `Pᵢ` on branch
  `bᵢ` (audit: the challenge goes on branch `bᵢ`) and `K i (bᵢ + 1)` on the other branch.
  The key coins `kc` of the draws are not read by `eagerOf H (PCfg.h2 P)` (`keys = uniform`,
  `dec = truth`, `sel = true`); the reduction draws them only because it draws `Draws` whole.
* **Handlers.** Every activation, the first included, is `POuter₀`'s (`pHandle`), run on the state;
  the program is lifted to `R0P`'s ports by the sender's `liftFlat`, which renames its wires and has
  no port to forward. No handler code is copied.

## Main definitions

* `selKeys`, `buildD`, `build`, `RState`, `flatOf`, `initR`, `runFlat`, `R0P`.

## Main results

* `R0P_comp_handle`: an activation of `R0P` composed with a key world `keyWorld P law` is `pHandle`
  on `flatOf r ch`, the key world's state (the challenge `ch`) unchanged.
* `R0P_isBounded`: if `keyS` makes at most `ck` calls and `encS` at most `ce`, `R0P` makes at most
  `Fintype.card P.Row * (ck + ce) + 17` calls in its initial sampler and at most `2` per activation
  (the challenge, then an activation of `POuter₀` of at most `1`: `pHandle_isQueryBounded`).
-/

@[expose] public section

namespace EchoOT.BatchOTq.Passive.Key

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOT.Passive EchoOT.BatchOT.CorruptSender
  EchoOT.BatchOTq.Sender EchoOT.BatchOTq.Sender.Key EchoOT.BatchOTq.Passive Cslib Cslib.Quantum
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)

variable {P : Params}

/-! ### The draws built on the challenge -/

/-- The keys of the prescribed cells under the reduction: `Pk i` on branch `bᵢ`, `K i a` on the
other branch (the first component of `selEquiv b (Pk, K)`). -/
def selKeys {ι X : Type} (b : ι → ZMod 2) (Pk : ι → X) (K : ι → ZMod 2 → X) : ι → ZMod 2 → X :=
  fun i a => if a = b i then Pk i else K i a

/-- **The draws built on the challenge** `ch = (Aᵢ, Pᵢ)ᵢ`: the row setup of `T₀` overwritten by
`A`, and the uniform keys with `Pᵢ` on branch `bᵢ`. -/
def buildD {H : RowHiding P} (d : Draws P H) (ch : Lattice.Challenge P) : Draws P H :=
  { d with T₀ := withSetup d.T₀ (fun i => (ch i).1),
           K := selKeys d.b (fun i => (ch i).2) d.K }

/-- **The state of `POuter₀` built on the challenge**: the eager state of `PCfg.h2` (uniform keys)
on the built draws. -/
def build (H : RowHiding P) (d : Draws P H) (ch : Lattice.Challenge P) : PSt P :=
  eagerOf H (PCfg.h2 P) (buildD d ch)

variable (P) in
/-- The reduction's state: the draws before the challenge is fetched, the state of `POuter₀`
after. -/
inductive RState (H : RowHiding P) : Type
  /-- No activation yet; the challenge is not fetched. -/
  | pending (d : Draws P H)
  /-- The state of `POuter₀`. -/
  | running (s : PSt P)

/-- The state of `POuter₀` of a reduction state, given the challenge. -/
def flatOf {H : RowHiding P} : RState P H → Lattice.Challenge P → PSt P
  | .pending d, ch => build H d ch
  | .running s, _ => s

/-! ### The machine -/

section Machine

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

variable (P) in
/-- The reduction's initial sampler: the draws of every hybrid (`drawAll`). -/
noncomputable def initR (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) : ProbComp (RState P H) := do
  let d ← drawAll P encS keyS H
  return .pending d

/-- One activation of `POuter₀`, run by the reduction. -/
noncomputable def runFlat (H : RowHiding P) (q : PIdx P) (s : PSt P) :
    ProbOracleComp (QPorts (Empty ⊕ RLend P q) (fun _ : KeyQ => Empty) (KeySpec P))
      (RSpec P q × RState P H) :=
  (fun x => (x.1, RState.running x.2)) <$> liftFlat P ((pHandle q).run s)

variable (P) in
/-- **The reduction of the passive lattice step.** At its first activation it fetches the challenge
and builds the state of `PCfg.h2` on it (`build`); every activation is `POuter₀`'s on that state. -/
noncomputable def R0P (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) : SenderRed P Empty where
  State := RState P H
  init := initR P encS keyS H
  handle q := fun r =>
    match r with
    | .pending d => liftC (V := Empty ⊕ RLend P q) (L := fun _ : KeyQ => Empty) (Q := KeySpec P)
        KeyQ.challenge >>= fun ch => runFlat H q (build H d ch)
    | .running s => runFlat H q s

end Machine

/-! ### The reduction composed with a key world -/

section Comp

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)

/-- **The closed form**: an activation of `R0P` composed with a key world, from the reduction state
`r` and the challenge `ch`, is `POuter₀`'s activation `pHandle` on `flatOf r ch`; the reduction is
then running and the key world's state is unchanged. -/
theorem R0P_comp_handle (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) (q : PIdx P)
    (r : RState P H) (ch : Lattice.Challenge P) :
    (((R0P P encS keyS H).comp ((keyWorld P law) κ)).handle q).run (r, ch) =
      (fun x => (x.1, (RState.running x.2, ch))) <$> (pHandle q).run (flatOf r ch) := by
  rw [QMachine.comp_handle_run_below]
  have hrun : ∀ s : PSt P,
      Equiv.prodAssoc (RSpec P q) (RState P H) (Lattice.Challenge P) <$>
          (keyBelow P law κ (RLend P q)).runFrom (runFlat H q s) ch =
        (fun x => (x.1, (RState.running x.2, ch))) <$> (pHandle q).run s := by
    intro s
    unfold runFlat
    erw [Machine.runFrom_map, runFrom_liftFlat, map_map_map]
    rfl
  cases r with
  | running s => exact hrun s
  | pending d =>
    change Equiv.prodAssoc (RSpec P q) (RState P H) (Lattice.Challenge P) <$>
      (keyBelow P law κ (RLend P q)).runFrom (liftC KeyQ.challenge >>= fun ch' =>
          runFlat H q (build H d ch')) ch = _
    erw [Machine.runFrom_bind, Machine.runFrom_query, QMachine.below_handle_inr]
    exact hrun (build H d ch)

end Comp

/-! ### The call budget -/

section Budget

open OracleComp (IsQueryBounded IsCostBounded)

/-- The sender's step is at most one call. -/
theorem sendStep_isQueryBounded (s : PSt P) (m : Flight P) : IsQueryBounded (sendStep s m) 1 := by
  unfold sendStep
  split
  · exact .pure _ _
  · exact .pure _ _
  · split
    · exact ((drawOpt_isQueryBounded _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega)
    · exact .pure _ _
  · exact .pure _ _

/-- The receiver's step is at most one call. -/
theorem recvStep_isQueryBounded (s : PSt P) (m : Flight P) : IsQueryBounded (recvStep s m) 1 := by
  unfold recvStep
  split
  · exact .pure _ _
  · split
    · split
      · exact ((drawOpt_isQueryBounded _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega)
      · exact .pure _ _
    · exact .pure _ _
  · split
    · split
      · exact .pure _ _
      · split <;> exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _

/-- A classical network activation is at most one call. -/
theorem netC_isQueryBounded (q : NetQ P) (s : PSt P) : IsQueryBounded (netC q s) 1 := by
  cases q with
  | deliver i =>
    simp only [netC]
    split
    · split
      · exact sendStep_isQueryBounded _ _
      · exact .pure _ _
    · split
      · exact .pure _ _
      · split
        · exact recvStep_isQueryBounded _ _
        · exact .pure _ _
  | read i => exact .pure _ _
  | inject i m => exact .pure _ _
  | ro c => exact .pure _ _

/-- **An activation of `POuter₀` is at most one call.** -/
theorem pHandle_isQueryBounded (q : PIdx P) (s : PSt P) : IsQueryBounded ((pHandle q).run s) 1 := by
  rcases q with ⟨i, x⟩ | _ | q
  · exact .pure _ _
  · exact .pure _ _
  · cases q with
    | ro c =>
      cases c <;>
        exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by omega)
    | deliver i =>
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isQueryBounded_sample (netC_isQueryBounded _ _))
    | read i =>
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isQueryBounded_sample (netC_isQueryBounded _ _))
    | inject i m =>
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isQueryBounded_sample (netC_isQueryBounded _ _))

/-- An activation of `POuter₀`, run by the reduction, is at most one call. -/
theorem runFlat_isQueryBounded (H : RowHiding P) (q : PIdx P) (s : PSt P) :
    IsQueryBounded (runFlat H q s) 1 := by
  have hl : ∀ x, IsQueryBounded (liftCall P (L := RLend P q) x) 1 := by
    rintro (op | ⟨g, _⟩)
    · exact IsCostBounded.query _
    · exact g.elim
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isQueryBounded_simulate_withSamples hl (pHandle_isQueryBounded q s))

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The draws of every hybrid: eleven uniform draws, the key coins and the sender's coins. -/
theorem drawAll_isQueryBounded (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) {ck ce : ℕ} (hk : IsQueryBounded keyS ck) (he : IsQueryBounded encS ce) :
    IsQueryBounded (drawAll P encS keyS H) (Fintype.card P.Row * (ck + ce) + 17) := by
  have u := uniform_isQueryBounded
  have hkc := samplePi_isQueryBounded (ι := P.Row) hk
  have hsc := sendCoinsS_isQueryBounded he
  refine ((u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ =>
      hkc.bind fun _ => (u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ =>
      hsc.bind fun _ => (u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ =>
      (u _).bind fun _ => IsCostBounded.pure _ 0).mono ?_
  rw [Nat.mul_add]
  omega

variable (P) in
/-- **The reduction's budget**: if `keyS` makes at most `ck` calls and `encS` at most `ce`, `R0P`
makes at most `Fintype.card P.Row * (ck + ce) + 17` calls in its initial sampler and at most `2` in
every activation (the challenge, then an activation of `POuter₀`). -/
theorem R0P_isBounded (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) {ck ce : ℕ} (hk : IsQueryBounded keyS ck) (he : IsQueryBounded encS ce) :
    (R0P P encS keyS H).IsBounded (Fintype.card P.Row * (ck + ce) + 17) := by
  refine ⟨((drawAll_isQueryBounded encS keyS H hk he).bind fun _ =>
      IsCostBounded.pure _ 0).mono (by omega), fun q r => ?_⟩
  cases r with
  | pending d =>
    have h2 : IsQueryBounded (liftC (V := Empty ⊕ RLend P q) (L := fun _ : KeyQ => Empty)
        (Q := KeySpec P) KeyQ.challenge >>= fun ch => runFlat H q (build H d ch)) 2 :=
      (IsCostBounded.query _).bind (m := 1) fun ch => runFlat_isQueryBounded H q (build H d ch)
    exact h2.mono (by omega)
  | running s => exact (runFlat_isQueryBounded H q s).mono (by omega)

end Budget

end EchoOT.BatchOTq.Passive.Key
