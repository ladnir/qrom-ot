module

public import EchoOT.BatchOTq.Passive.Pilot
public import EchoOT.BatchOT.Passive.Proofs.OracleReads
public import CslibFrontier.Probability.PMF.Uniform

/-!
# Step 5a of the passive chain: the tags and the flight-6 pads from `(W, U)`

`step5aP`: the hybrids `h4` and `h5a` run every program alike. They differ in `emb` (`h5a` embeds
`W`, `U` at the hidden cells of the nonce `n = (r, Δ₀)` of the table) and `view` (`h4` reads the
tags and the flight-6 pads from the table, `h5a` takes them from `W`, `U`). Their initial laws are
equal (`init₀_h4_h5a`), by a change of variables of the draws.

## Proof

`swapW` maps the draws `d` to the draws with initial table `embT n W U T₀` and with `W`, `U`
replaced by the values `readW n T₀ W`, `readY n T₀` read back from `T₀`. For fixed other coins this
is an involution of the three uniform draws `(W, U, T₀)` (`embT_read`, `readW_embT`, `readY_embT`),
so it preserves the law of `drawAll` (`drawAll_map_swapW`, after moving `T₀` last). And
`eagerOf h4 ∘ swapW = eagerOf h5a` (`eagerOf_h4_swapW`):

* the table of `h4` at `swapW d` is the table of `h5a` at `d` (`programFirst_embT`: the programming
  and the embedding touch different cells);
* the honest tags on the embedded table are `hiddenTags` of `W` (`tags_embT`), whose zero-column
  bits are the same on both tables (`hiddenTags_embT`);
* the flight-6 pads read from the embedded table are `U` (`embT_out_hidden`).

The packet, digest and every other field are the same (the packet reads only setup, shared and
address cells, which the embedding does not touch).

## Main results

* `stateOf`, `eagerOf_h4`, `eagerOf_state`: closed forms of the eager states of `h4`, `h5a`, `h5`.
* `hiddenTags_embT`, `swapW`, `eagerOf_h4_swapW`, `drawAll_map_swapW`, `init₀_h4_h5a`.
* `step5aP`, `step5aP_exec`: the runs of `h4` and `h5a` are equal.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Passive.Oracle

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOT.Passive EchoOT.BatchOT.Passive.Proofs
  EchoOT.BatchOT.Passive.Proofs.Oracle Cslib Cslib.Quantum Cslib.Probability
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {P : Params} {H : RowHiding P}

/-! ### Closed forms of the eager states -/

/-- The eager state of the hybrids `h4`, `h5a`, `h5` on the table `T`, with tags `tg` and flight-6
pads `O`: zero labels and both tails of every row hidden, the true labels (accept), the correction
drawn at flight 5, the output `select msgs σ`. -/
def stateOf (T : P.Table) (d : Draws P H) (tg : P.Check → ZMod 2 → ZMod 2)
    (O : Fin P.n → ZMod 2 → P.M) : PSt P :=
  PSt.start ⟨T, d.Hb, firstFlight d.n,
      tailPacket H Finset.univ T d.sc (firstFlight d.n) (fun _ _ => 0) d.tl,
      d.Hb (tailPacket H Finset.univ T d.sc (firstFlight d.n) (fun _ _ => 0) d.tl), d.ρ, tg, true,
      d.ab, d.sc.ζ, none⟩
    none (some O)

/-- The eager state of `h4`: tags and pads read from the table. -/
theorem eagerOf_h4 (d : Draws P H) :
    eagerOf H (PCfg.h4 P) d = stateOf (d.table (PCfg.h4 P)) d
      (Sender.tags (d.table (PCfg.h4 P)) d.sc d.ρ) (tablePad (d.table (PCfg.h4 P)) d.sc d.ρ d.ab) :=
  rfl

/-- The eager state of `h5a`: tags and pads from `W`, `U`. -/
theorem eagerOf_h5a (d : Draws P H) :
    eagerOf H (PCfg.h5a P) d = stateOf (d.table (PCfg.h5a P)) d
      (hiddenTags ((d.table (PCfg.h5a P)).checkExp d.ρ)
        (fun j => (d.table (PCfg.h5a P)).bit d.sc.η d.ρ j 0 0) d.W) d.U :=
  rfl

/-- The eager state of `h5`: tags and pads from `W`, `U`. -/
theorem eagerOf_h5 (d : Draws P H) :
    eagerOf H (PCfg.h5 P) d = stateOf (d.table (PCfg.h5 P)) d
      (hiddenTags ((d.table (PCfg.h5 P)).checkExp d.ρ)
        (fun j => (d.table (PCfg.h5 P)).bit d.sc.η d.ρ j 0 0) d.W) d.U :=
  rfl

/-! ### The embedding and the tags -/

/-- **The known zero-column tags are the same on the embedded table**: `hiddenTags` reads the table
only at slot `0` of a zero column, which is never a hidden cell. -/
theorem hiddenTags_embT (η : P.Salt) (ρ : P.Seed) (ζ : P.OutSalt) (ab : P.OutSeed) (n : Nonce P)
    (W : P.Check → ZMod 2 → ZMod 2) (Y : Fin P.n → ZMod 2 → P.M) (X : P.Table)
    (W' : P.Check → ZMod 2 → ZMod 2) :
    hiddenTags ((embT η ρ ζ ab n W Y X).checkExp ρ) (fun j => (embT η ρ ζ ab n W Y X).bit η ρ j 0 0)
      W' = hiddenTags (X.checkExp ρ) (fun j => X.bit η ρ j 0 0) W' := by
  funext j v
  change (if P.column (X.checkExp ρ) j = 0 ∧ v = 0 then (embT η ρ ζ ab n W Y X).bit η ρ j 0 0
      else W' j v) = if P.column (X.checkExp ρ) j = 0 ∧ v = 0 then X.bit η ρ j 0 0 else W' j v
  by_cases hz : P.column (X.checkExp ρ) j = 0 ∧ v = 0
  · rw [ite_eq_left hz, ite_eq_left hz]
    unfold embT Params.Table.bit
    rw [embP, ite_eq_right (fun hc => hc.2.2.1 ⟨hz.1, rfl⟩)]
  · rw [ite_eq_right hz, ite_eq_right hz]

/-! ### The change of variables -/

/-- **The change of variables of step 5a**: the initial table embedded with `W`, `U` at the hidden
cells of the nonce `(r, Δ₀)`, and `W`, `U` replaced by the values read back from the initial
table. -/
def swapW (d : Draws P H) : Draws P H :=
  { d with
    T₀ := embT d.sc.η d.ρ d.sc.ζ d.ab (d.sc.r, d.sc.Δ₀) d.W d.U d.T₀
    W := readW d.sc.η d.ρ (d.sc.r, d.sc.Δ₀) d.T₀ d.W
    U := readY d.ρ d.sc.ζ d.ab (d.sc.r, d.sc.Δ₀) d.T₀ }

/-- The table of `h4` at `swapW d` is the table of `h5a` at `d`. -/
theorem table_h4_swapW (d : Draws P H) :
    (swapW d).table (PCfg.h4 P) = d.table (PCfg.h5a P) :=
  programFirst_embT d.sc.η d.ρ d.sc.ζ d.ab (d.sc.r, d.sc.Δ₀) d.W d.U d.T₀ _ _ _

/-- **`eagerOf h4 ∘ swapW = eagerOf h5a`.** -/
theorem eagerOf_h4_swapW (d : Draws P H) :
    eagerOf H (PCfg.h4 P) (swapW d) = eagerOf H (PCfg.h5a P) d := by
  rw [eagerOf_h4, eagerOf_h5a, table_h4_swapW]
  have h1 : Sender.tags (d.table (PCfg.h5a P)) d.sc d.ρ =
      hiddenTags ((d.table (PCfg.h5a P)).checkExp d.ρ)
        (fun j => (d.table (PCfg.h5a P)).bit d.sc.η d.ρ j 0 0) d.W :=
    (tags_embT d.sc.η d.sc.D₀ d.sc.D₁ d.sc.enc d.sc.ζ d.ρ d.ab (d.sc.r, d.sc.Δ₀) d.W d.U
      (d.table (PCfg.h4 P))).trans
      (hiddenTags_embT d.sc.η d.ρ d.sc.ζ d.ab (d.sc.r, d.sc.Δ₀) d.W d.U
        (d.table (PCfg.h4 P)) d.W).symm
  have h2 : tablePad (d.table (PCfg.h5a P)) d.sc d.ρ d.ab = d.U :=
    funext fun j => funext fun s =>
      embT_out_hidden d.sc.η d.ρ d.sc.ζ d.ab (d.sc.r, d.sc.Δ₀) d.W d.U (d.table (PCfg.h4 P)) j s
  exact congrArg₂ (stateOf (d.table (PCfg.h5a P)) d) h1 h2

section Law

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)

omit [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt] in
/-- **The embedding is a change of variables of three uniform draws**: for fixed `η`, `ρ`, `ζ`,
`ab`, `n`, the map `(W, U, T) ↦ (readW n T W, readY n T, embT n W U T)` is an involution, so it
preserves the uniform law of `(W, U, T)`. -/
theorem uniform_embT {γ : Type} (η : P.Salt) (ρ : P.Seed) (ζ : P.OutSalt) (ab : P.OutSeed)
    (n : Nonce P)
    (k : P.Table → (P.Check → ZMod 2 → ZMod 2) → (Fin P.n → ZMod 2 → P.M) → PMF γ) :
    ((𝒰 (P.Check → ZMod 2 → ZMod 2)).bind fun W => (𝒰 (Fin P.n → ZMod 2 → P.M)).bind fun U =>
      (𝒰 P.Table).bind fun T =>
        k (embT η ρ ζ ab n W U T) (readW η ρ n T W) (readY ρ ζ ab n T)) =
    ((𝒰 (P.Check → ZMod 2 → ZMod 2)).bind fun W => (𝒰 (Fin P.n → ZMod 2 → P.M)).bind fun U =>
      (𝒰 P.Table).bind fun T => k T W U) := by
  -- three uniform draws are one uniform draw of the triple
  have htriple : ∀ g : (P.Check → ZMod 2 → ZMod 2) → (Fin P.n → ZMod 2 → P.M) → P.Table → PMF γ,
      ((𝒰 (P.Check → ZMod 2 → ZMod 2)).bind fun W => (𝒰 (Fin P.n → ZMod 2 → P.M)).bind fun U =>
        (𝒰 P.Table).bind fun T => g W U T) =
      (𝒰 ((P.Check → ZMod 2 → ZMod 2) × (Fin P.n → ZMod 2 → P.M) × P.Table)).bind fun p =>
        g p.1 p.2.1 p.2.2 := by
    intro g
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod (P.Check → ZMod 2 → ZMod 2)
        ((Fin P.n → ZMod 2 → P.M) × P.Table),
      ← Cslib.Probability.PMF.uniformOfFintype_prod (Fin P.n → ZMod 2 → P.M) P.Table]
    simp only [PMF.bind_bind, PMF.bind_map]
    rfl
  let φ : (P.Check → ZMod 2 → ZMod 2) × (Fin P.n → ZMod 2 → P.M) × P.Table →
      (P.Check → ZMod 2 → ZMod 2) × (Fin P.n → ZMod 2 → P.M) × P.Table := fun p =>
    (readW η ρ n p.2.2 p.1, readY ρ ζ ab n p.2.2, embT η ρ ζ ab n p.1 p.2.1 p.2.2)
  have hφ : Function.Involutive φ := by
    rintro ⟨W, U, T⟩
    exact Prod.ext (readW_embT η ρ ζ ab n W U T)
      (Prod.ext (readY_embT η ρ ζ ab n W U T) (embT_read η ρ ζ ab n W U T))
  rw [htriple, htriple]
  exact Cslib.Probability.PMF.uniformOfFintype_bind_equiv hφ.toPerm fun p => k p.2.2 p.1 p.2.1

variable (H)

/-- **`swapW` preserves the law of the draws.** -/
theorem drawAll_map_swapW :
    (drawAll P encS keyS H).eval.map swapW = (drawAll P encS keyS H).eval := by
  simp only [drawAll, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map]
  simp only [PMF.bind_comm (𝒰 P.Table)]
  refine congrArg _ (funext fun Hb => ?_)
  refine congrArg _ (funext fun n => ?_)
  refine congrArg _ (funext fun b => ?_)
  refine congrArg _ (funext fun kc => ?_)
  refine congrArg _ (funext fun K => ?_)
  refine congrArg _ (funext fun ρ => ?_)
  refine congrArg _ (funext fun ab => ?_)
  refine congrArg _ (funext fun sc => ?_)
  refine congrArg _ (funext fun tl => ?_)
  refine congrArg _ (funext fun c => ?_)
  exact uniform_embT sc.η ρ sc.ζ ab (sc.r, sc.Δ₀)
    fun T₀ W U => PMF.pure (⟨T₀, Hb, n, b, kc, K, ρ, ab, sc, tl, c, W, U⟩ : Draws P H)

/-- **The initial laws of `h4` and `h5a` are equal.** -/
theorem init₀_h4_h5a :
    (init₀ P encS keyS H (PCfg.h4 P)).eval = (init₀ P encS keyS H (PCfg.h5a P)).eval := by
  rw [init₀_eval, init₀_eval]
  conv_lhs => rw [← drawAll_map_swapW H encS keyS]
  rw [PMF.map_comp]
  exact congrArg (PMF.map · _) (funext eagerOf_h4_swapW)

/-! ### The step -/

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}

/-- **Step 5a**: the hybrids `h4` and `h5a` run every program `Y` on the world interface, from
every state `ρ` of its wires, alike. -/
theorem step5aP (Y : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (POuter P encS keyS H (PCfg.h4 P)).run Y ρ = (POuter P encS keyS H (PCfg.h5a P)).run Y ρ :=
  run_eq_of_map_on (POuter P encS keyS H (PCfg.h4 P)) (POuter P encS keyS H (PCfg.h5a P))
    (fun _ => True) id
    (fun q s _ => ⟨_, ((POuter P encS keyS H (PCfg.h5a P)).handle q).run s, id, fun _ => trivial,
      (id_map _).symm, (id_map _).symm⟩)
    ((init₀_h4_h5a H encS keyS).trans (PMF.map_id _).symm) (fun _ _ => trivial) Y ρ

/-- **Step 5a, with the adversary in front** (the environment form of `PassiveCase`). -/
theorem step5aP_exec {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}
    (A : QExecAdversary 2 (BatchInput P) (OTOutput P.Output) (NetQ P) (NetR P) AdvQ AdvR
      (fun _ => LP P) (fun _ => LN P) LAdv) (κ : ℕ)
    {β : Type} (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) β)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (POuter P encS keyS H (PCfg.h4 P))).run Z ρ =
      (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (POuter P encS keyS H (PCfg.h5a P))).run Z ρ :=
  QMachine.run_comp_congr _ (fun Y σ => step5aP H encS keyS Y σ) Z ρ

end Law

end EchoOT.BatchOTq.Passive.Oracle
