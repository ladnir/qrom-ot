module

public import EchoOT.BatchOTq.Passive.Key.Red
public import EchoOT.BatchOTq.Sender.Key.Step
public import EchoOT.BatchOT.Passive.Proofs.LatticeSel
public import CslibFrontier.Probability.PMF.Uniform

/-!
# Step 2 of the passive chain: the reduction `R0P` against the two worlds of the key game

`(R0P P encS keyS H).comp ((KeyGame P keyS).left κ)` runs as `POuter … (PCfg.h1b P)` (the honest
key on branch `bᵢ`), and `(R0P P encS keyS H).comp ((KeyGame P keyS).right κ)` runs as
`POuter … (PCfg.h2 P)` (both prescribed keys uniform), for every program and every state of its
wires. Both are `QMachine.run_eq_of_map` with the map `flatP` (the reduction's state, before the
challenge is fetched, goes to the state built on the challenge): every activation of the composite
is `POuter₀`'s on the mapped state (`R0P_comp_handle`), so what is left is the initial laws.

* **Uniform keys (right).** The challenge's setup `A`, written over the table `T₀` of the draws, is
  a uniform table (`drawAll_setup`, from the sender's `uniform_withSetup`). The challenge key `Pᵢ`
  on branch `bᵢ` and the uniform key `K i (bᵢ + 1)` of the draws are together a uniform key pair,
  the overwritten `K i bᵢ` averaging out (`drawAll_keys`, from the vendored `selEquiv`).
* **Real keys (left).** `PCfg.h1b` and `PCfg.h2` differ only in `keys`. With the key coins of the
  draws replaced by the challenge's coins `kc` and the row setup by the challenge's `A`, the
  selected keys of `h1b` (`pubKey Aᵢ kcᵢ` on branch `bᵢ`, `K i a` on the other) are the keys the
  reduction writes, so the two eager states are equal (`eagerOf_h1b_eq_build`, by `rfl`). The
  challenge's coins have the law of the draws' key coins, which the reduction draws but never reads
  (`drawAll_kc`).

## Main definitions

* `flatP`: the map of the identifications.

## Main results

* `sel_uniform`, `drawAll_setup`, `drawAll_kc`, `drawAll_keys`: the changes of variables of the
  draws.
* `R0P_comp_run_eq`: `R0P` composed with a key world runs as `POuter cfg`, given the initial laws.
* `R0P_comp_right_run`, `R0P_comp_left_run`: the two identifications.
* `step2P`: the gap of hybrids `h1b` and `h2`, in `PassiveCase`'s composite, is `PassiveCase`'s
  advantage term with `R0P`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Passive.Key

open EchoOT.BatchOT EchoOT.BatchOTq EchoOT.BatchOT.Passive EchoOT.BatchOT.CorruptSender
  EchoOT.BatchOTq.Sender EchoOT.BatchOTq.Sender.Key EchoOT.BatchOTq.Passive Cslib Cslib.Quantum
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)
open EchoOT.BatchOT.Passive.Proofs.Lattice (selEquiv)

local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

/-! ### Relabelling the keys -/

/-- **Relabelling by branch, as a law.** A uniform key `Pk i` on branch `bᵢ` and a uniform key
pair `K`, of which only the other branch is kept, are together a uniform key pair. -/
theorem sel_uniform {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    (b : ι → ZMod 2) :
    ((𝒰 (ι → X)).bind fun Pk => (𝒰 (ι → ZMod 2 → X)).bind fun K => PMF.pure (selKeys b Pk K)) =
      𝒰 (ι → ZMod 2 → X) :=
  (Cslib.Probability.PMF.uniformOfFintype_bind_bind_fst_equiv (selEquiv b) PMF.pure).trans
    (PMF.bind_pure _)

variable {P : Params}

/-! ### Changes of variables of the draws -/

section Draws

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)

/-- **The row setup written over the table of the draws**: drawing the row setup `A` and the draws,
the draws with the row setup of `T₀` overwritten by `A` have the law of the draws. -/
theorem drawAll_setup [Nonempty P.RowPub] {β : Type} (G : Draws P H → PMF β) :
    ((𝒰 (P.Row → P.RowPub)).bind fun A => (drawAll P encS keyS H).eval.bind fun d =>
        G { d with T₀ := withSetup d.T₀ A }) =
      (drawAll P encS keyS H).eval.bind G := by
  have hT : 𝒰 P.Table = (𝒰 (P.Row → P.RowPub)).bind fun A =>
      (𝒰 P.Table).bind fun T => PMF.pure (withSetup T A) :=
    ((uniform_withSetup PMF.pure).trans (PMF.bind_pure _)).symm
  simp only [drawAll, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_bind, PMF.pure_bind]
  conv_rhs => rw [hT]
  simp only [PMF.bind_bind, PMF.pure_bind]

/-- **Fresh key coins**: drawing key coins `kc'` and the draws, the draws with their key coins
replaced by `kc'` have the law of the draws. -/
theorem drawAll_kc {β : Type} (G : Draws P H → PMF β) :
    ((samplePi (ι := P.Row) keyS).eval.bind fun kc' => (drawAll P encS keyS H).eval.bind fun d =>
        G { d with kc := kc' }) =
      (drawAll P encS keyS H).eval.bind G := by
  simp only [drawAll, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_bind, PMF.pure_bind, PMF.bind_const]
  simp only [PMF.bind_comm (samplePi (ι := P.Row) keyS).eval (𝒰 P.Table),
    PMF.bind_comm (samplePi (ι := P.Row) keyS).eval (𝒰 P.BindTable),
    PMF.bind_comm (samplePi (ι := P.Row) keyS).eval (𝒰 (FirstNonce P)),
    PMF.bind_comm (samplePi (ι := P.Row) keyS).eval (𝒰 (P.Row → ZMod 2))]

/-- **The selected keys of the draws**: drawing a key `Pk i` per row and the draws, the draws with
`Pk i` on branch `bᵢ` of their uniform keys have the law of the draws. -/
theorem drawAll_keys {β : Type} (G : Draws P H → PMF β) :
    ((𝒰 (P.Row → P.Key)).bind fun Pk => (drawAll P encS keyS H).eval.bind fun d =>
        G { d with K := selKeys d.b Pk d.K }) =
      (drawAll P encS keyS H).eval.bind G := by
  simp only [drawAll, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
    PMF.bind_bind, PMF.pure_bind]
  simp only [PMF.bind_comm (𝒰 (P.Row → P.Key)) (𝒰 P.Table),
    PMF.bind_comm (𝒰 (P.Row → P.Key)) (𝒰 P.BindTable),
    PMF.bind_comm (𝒰 (P.Row → P.Key)) (𝒰 (FirstNonce P)),
    PMF.bind_comm (𝒰 (P.Row → P.Key)) (𝒰 (P.Row → ZMod 2)),
    PMF.bind_comm (𝒰 (P.Row → P.Key)) (samplePi (ι := P.Row) keyS).eval]
  refine congrArg _ (funext fun T₀ => congrArg _ (funext fun Hb => congrArg _ (funext fun n =>
    congrArg _ (funext fun b => congrArg _ (funext fun kc => ?_)))))
  conv_rhs => rw [← sel_uniform b]
  simp only [PMF.bind_bind, PMF.pure_bind]

end Draws

/-! ### The identifications -/

/-- The map of the identifications: a state of the reduction composed with a key world goes to the
state of `POuter₀` it stands for. -/
def flatP {H : RowHiding P} (s : RState P H × Lattice.Challenge P) : PSt P := flatOf s.1 s.2

/-- A map undone by another is the identity (by induction on the program). -/
private theorem map_map_inv {Q : Type} {spec : Q → Type} {α β : Type} (f : α → β) (g : β → α)
    (h : ∀ a, g (f a) = a) (x : ProbOracleComp spec α) : g <$> (f <$> x) = x := by
  induction x with
  | pure a => exact congrArg _ (h a)
  | liftBind a cont ih => exact congrArg (PFunctor.FreeM.liftBind a) (funext ih)

section Ident

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)

/-- **`R0P` composed with a key world runs as `POuter cfg`**, once the initial law of `POuter cfg`
is that of the composite mapped by `flatP`. -/
theorem R0P_comp_run_eq (law : ProbComp (Lattice.Challenge P)) (κ : ℕ) (cfg : PCfg P)
    (hinit : (POuter P encS keyS H cfg).init.eval =
      ((R0P P encS keyS H).comp ((keyWorld P law) κ)).init.eval.map flatP)
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((R0P P encS keyS H).comp ((keyWorld P law) κ)).run Z ρ = (POuter P encS keyS H cfg).run Z ρ :=
  QMachine.run_eq_of_map _ _ flatP hinit (fun q s => by
    obtain ⟨r, ch⟩ := s
    refine (congrArg (Functor.map fun x => (x.1, flatP x.2))
      (R0P_comp_handle encS keyS H law κ q r ch)).trans ?_
    exact map_map_inv _ _ (fun _ => rfl) _) Z ρ

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
/-- The real eager state of `h1b`, on the draws with the challenge's setup and key coins, is the
state the reduction builds on the real challenge. -/
theorem eagerOf_h1b_eq_build (d : Draws P H) (A : P.Row → P.RowPub) (kc : P.Row → P.KeyCoins) :
    eagerOf H (PCfg.h1b P) { { d with kc := kc } with T₀ := withSetup d.T₀ A } =
      build H d (fun i => (A i, P.pubKey (A i) (kc i))) :=
  rfl

variable [Nonempty P.RowPub]

/-- **The initial law of the right world**: uniform keys. -/
theorem init_right (κ : ℕ) :
    (POuter P encS keyS H (PCfg.h2 P)).init.eval =
      ((R0P P encS keyS H).comp ((keyWorld P (keyUniform P)) κ)).init.eval.map flatP := by
  have hR : ((R0P P encS keyS H).comp ((keyWorld P (keyUniform P)) κ)).init.eval.map flatP =
      (𝒰 (P.Row → P.RowPub)).bind fun A => (𝒰 (P.Row → P.Key)).bind fun Pk =>
        (drawAll P encS keyS H).eval.bind fun d =>
          PMF.pure (build H d (fun i => (A i, Pk i))) := by
    simp only [QMachine.comp, R0P, initR, keyWorld, keyUniform, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind]
    rfl
  rw [hR]
  show (init₀ P encS keyS H (PCfg.h2 P)).eval = _
  rw [init₀_eval, ← PMF.bind_pure_comp]
  refine (drawAll_setup encS keyS H _).symm.trans (congrArg _ (funext fun A => ?_))
  exact (drawAll_keys encS keyS H _).symm

/-- **The initial law of the left world**: the honest key on branch `bᵢ`. -/
theorem init_left (κ : ℕ) :
    (POuter P encS keyS H (PCfg.h1b P)).init.eval =
      ((R0P P encS keyS H).comp ((keyWorld P (keyReal P keyS)) κ)).init.eval.map flatP := by
  have hR : ((R0P P encS keyS H).comp ((keyWorld P (keyReal P keyS)) κ)).init.eval.map flatP =
      (𝒰 (P.Row → P.RowPub)).bind fun A => (samplePi (ι := P.Row) keyS).eval.bind fun kc =>
        (drawAll P encS keyS H).eval.bind fun d =>
          PMF.pure (build H d (fun i => (A i, P.pubKey (A i) (kc i)))) := by
    simp only [QMachine.comp, R0P, initR, keyWorld, keyReal, ProbComp.eval_bind,
      ProbComp.eval_pure, ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
      PMF.pure_bind]
    rfl
  rw [hR]
  show (init₀ P encS keyS H (PCfg.h1b P)).eval = _
  rw [init₀_eval, ← PMF.bind_pure_comp]
  refine (drawAll_setup encS keyS H _).symm.trans (congrArg _ (funext fun A => ?_))
  refine (drawAll_kc encS keyS H _).symm.trans (congrArg _ (funext fun kc => ?_))
  exact congrArg _ (funext fun d => congrArg PMF.pure (eagerOf_h1b_eq_build H d A kc))

variable {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
  (Z : ProbOracleComp (QPorts WZ (RLend P) (RSpec P)) α) (ρ : DeviceState (Wires.card WZ) Ref Unit)

/-- **Uniform keys: `R0P` against the right world runs as `POuter h2`.** -/
theorem R0P_comp_right_run (κ : ℕ) :
    ((R0P P encS keyS H).comp ((KeyGame P keyS).right κ)).run Z ρ =
      (POuter P encS keyS H (PCfg.h2 P)).run Z ρ :=
  R0P_comp_run_eq encS keyS H (keyUniform P) κ (PCfg.h2 P) (init_right encS keyS H κ) Z ρ

/-- **Real keys: `R0P` against the left world runs as `POuter h1b`.** -/
theorem R0P_comp_left_run (κ : ℕ) :
    ((R0P P encS keyS H).comp ((KeyGame P keyS).left κ)).run Z ρ =
      (POuter P encS keyS H (PCfg.h1b P)).run Z ρ :=
  R0P_comp_run_eq encS keyS H (keyReal P keyS) κ (PCfg.h1b P) (init_left encS keyS H κ) Z ρ

end Ident

/-! ### Step 2 -/

section Step

variable [Nonempty P.RowPub] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)

/-- **Step 2**: in the composite of `PassiveCase`, the gap between the hybrids `h1b` and `h2` is the
advantage term of `PassiveCase` with the reduction `R0P` (left world real keys, `h1b`; right world
uniform keys, `h2`). -/
theorem step2P {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    {WZ : Type} [Wires WZ] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) :
    |(((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          (POuter P encS keyS H (PCfg.h1b P))).run Z ρ).toOuterMeasure S).toReal -
      (((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          (POuter P encS keyS H (PCfg.h2 P))).run Z ρ).toOuterMeasure S).toReal| =
    |(((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((R0P P encS keyS H).comp ((KeyGame P keyS).left κ))).run Z ρ).toOuterMeasure S).toReal -
      (((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          ((R0P P encS keyS H).comp ((KeyGame P keyS).right κ))).run Z ρ).toOuterMeasure
            S).toReal| := by
  have hl : (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((R0P P encS keyS H).comp ((KeyGame P keyS).left κ))).run Z ρ =
      (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (POuter P encS keyS H (PCfg.h1b P))).run Z ρ :=
    QMachine.run_comp_congr _ (fun Y σ => R0P_comp_left_run encS keyS H Y σ κ) Z ρ
  have hr : (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((R0P P encS keyS H).comp ((KeyGame P keyS).right κ))).run Z ρ =
      (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (POuter P encS keyS H (PCfg.h2 P))).run Z ρ :=
    QMachine.run_comp_congr _ (fun Y σ => R0P_comp_right_run encS keyS H Y σ κ) Z ρ
  rw [hl, hr]

end Step

end EchoOT.BatchOTq.Passive.Key
