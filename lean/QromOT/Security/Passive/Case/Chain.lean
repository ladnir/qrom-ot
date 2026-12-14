module

public import QromOT.Security.Passive.Prog.Step0b
public import QromOT.Security.Passive.Prog.Step6
public import QromOT.Security.Passive.Dec.Step1
public import QromOT.Security.Passive.Dec.Step1b
public import QromOT.Security.Passive.Key.Step
public import QromOT.Security.Passive.Oracle.Step5
public import QromOT.Security.Passive.SimP.Both
public import QromOT.Security.Reduction.Budget

/-!
# The passive chain (`C = ∅`)

The chain of the passive case, every step on the environment composite of `PassiveCase`:

```
real =0b h0 ≈1 h1 =1b h1b ≈2(R0P) h2 = tails ∅ ≈3 h3 = tails univ =4 h4 =5a h5a ≈5 h5 =6 h6
  =7 ideal(simP)
```

(`hX` is the hybrid `POuter P encS keyS H (PCfg.hX P)`.) Steps 3 (`|Row| · 2 τ`) and 4 (exact) are
taken as hypotheses in fixed forms, `EnvLeP` and `EnvEqP`, until their proofs land (P1 (d),
`Passive/Tails/`); so is `OutOnto P`, which P1 (d) derives from `P.Sound` (`outOntoOfSound`). Every
other step is proved: 0+0b, 6 by P1 (a), 1, 1b by P1 (b), 2 by P1 (c), 5a, 5 by P1 (e), 7 by P1 (f).

The bound is `εP S H Qm Qb = S.decFail + |Row| · 2 τ + 2 Qm/√|{Δ // π Δ = 1}|`
(`Passive/Statement.lean`), the sum of steps 1, 3 and 5 (`εP_eq`); step 2 is the key-game term of
`PassiveCase`.

## Main definitions

* `EnvEqP`, `EnvLeP`: the forms of the hypotheses (H4) and (H3).

## Main results

* `εP_eq`: `εP` is the sum of the step bounds.
* `passiveCase_of_steps`: `PassiveCase` for `simP` and `R0P` with the bound `εP S H`, given (H3),
  (H4) and `OutOnto P`.
* `passiveCase_of_budgets`, `passiveCase_qAdvantage_le`: any `PassiveCase` at the polynomial
  budgets, as an event bound and as a bound on `qAdvantage` (the passive siblings of
  `Final.senderCase_of_budgets`, `Final.senderCase_qAdvantage_le`).
* `passiveCase_qAdvantage_le_of_steps`: the passive chain as a bound on `qAdvantage`.
* `bothCase_qAdvantage`: with both parties corrupted, the advantage against `simB` is `0`.
-/

@[expose] public section

namespace QromOT.BatchOTq.Passive.Case

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOT.Passive QromOT.BatchOTq.Passive
  Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Rows (RowHiding)

variable {P : Params}

/-! ### The bound and the forms of the open steps -/

/-- **`εP` is the sum of the step bounds**: step 1 (`S.decFail`), step 3 (`|Row| · 2 τ`) and
step 5 (`2 Qm/√|{Δ // π Δ = 1}|`). -/
theorem εP_eq (S : P.Sound) (H : RowHiding P) (Qm Qb : ℕ) :
    εP P S H Qm Qb =
      S.decFail + Fintype.card P.Row * (2 * H.τ) +
        2 * (Qm : ℝ) / √(Fintype.card {Δ : P.L // P.π Δ = 1} : ℝ) :=
  rfl

variable (P) in
/-- **An exact step on the passive environment composite**: for every adversary, environment
program and state, the composites of the adversary, lifted past the party port with no party
corrupted, with `N₁` and with `N₂` run alike. The form of (H4). -/
def EnvEqP {O : Type} [Wires O]
    (N₁ N₂ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P)) : Prop :=
  ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    (WZ : Type) [Wires WZ] (Ref : Type) [Fintype Ref] [DecidableEq Ref] (α : Type)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit),
    (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp N₁).run
        Z ρ =
      (((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp N₂).run
        Z ρ

variable (P) in
/-- **A step with a constant error on the passive environment composite**: for every adversary,
environment program, state and event, the composites with `N₁` and `N₂` give the event
probabilities within `ε`. The form of (H3), at `ε = |Row| · 2 τ`. -/
def EnvLeP {O : Type} [Wires O]
    (N₁ N₂ : QMachine O (fun _ : Empty => Empty) OracleSpec.empty (RLend P) (RSpec P))
    (ε : ℝ) : Prop :=
  ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    (WZ : Type) [Wires WZ] (Ref : Type) [Fintype Ref] [DecidableEq Ref] (α : Type)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α),
    |(((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          N₁).run Z ρ).toOuterMeasure S).toReal -
      (((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          N₂).run Z ρ).toOuterMeasure S).toReal| ≤ ε

/-! ### The chain -/

section Chain

variable [Nonempty P.RowPub] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- **The passive case from its steps**: `PassiveCase` holds for the simulator `simP P encS H` and
the reduction `R0P P encS keyS H` with the bound `εP S H`, given `S : P.Sound` (its `pad_two` for
step 0b, `dec_correct` for step 1), the coin laws `hk`, `he`, `HonestFormat P`, `OutOnto P`, and the
two open steps in their fixed forms: (H3) `|h2 − h3| ≤ |Row| · 2 τ` and (H4) `h3 = h4`. -/
theorem passiveCase_of_steps (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (S : P.Sound) (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw)
    (hfmt : HonestFormat P) (hO : OutOnto P)
    (h3 : EnvLeP P (POuter P encS keyS H (PCfg.h2 P)) (POuter P encS keyS H (PCfg.h3 P))
      (Fintype.card P.Row * (2 * H.τ)))
    (h4 : EnvEqP P (POuter P encS keyS H (PCfg.h3 P)) (POuter P encS keyS H (PCfg.h4 P))) :
    PassiveCase P encS keyS (fun _ => SimP.simP P encS H) (fun _ => Key.R0P P encS keyS H)
      (εP P S H) := by
  intro AdvQ AdvR LAdv A κ WZ _ Ref _ _ α Z ρ E Qm Qb hQm _hQb
  -- the exact steps at the two ends: 0+0b and 7
  rw [Prog.step0bP_exec encS keyS H S.pad_two κ A Z ρ, SimP.step7P P encS keyS H A κ Z ρ]
  -- the exact inner steps
  have e1b := Dec.step1bP_env encS keyS H A κ Z ρ
  have e4 := h4 AdvQ AdvR LAdv A κ WZ Ref α Z ρ
  have e5a := Oracle.step5aP_exec H encS keyS A κ Z ρ
  have e6 := Prog.step6P_comp encS keyS H
    ((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))) Z ρ
  -- the steps with an error
  have d1 := Dec.step1P_env encS keyS H S hk he hfmt A κ Z ρ E
  have d2 := Key.step2P encS keyS H A κ Z ρ E
  have d3 := h3 AdvQ AdvR LAdv A κ WZ Ref α Z ρ E
  have d5 := Oracle.step5P_exec H encS keyS hO A κ Z hQm ρ E
  -- glue the exact steps into the neighbouring bounds
  rw [e1b] at d1
  rw [e4, e5a] at d3
  rw [e6] at d5
  rw [εP_eq]
  obtain ⟨d1l, d1r⟩ := abs_le.mp d1
  obtain ⟨d3l, d3r⟩ := abs_le.mp d3
  obtain ⟨d5l, d5r⟩ := abs_le.mp d5
  have d2' := le_of_eq d2
  obtain ⟨d2l, d2r⟩ := abs_le.mp d2'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Chain

/-! ### At the polynomial budgets -/

section Budgets

variable [Nonempty P.RowPub] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  {encS : ProbComp P.EncCoins} {keyS : ProbComp P.KeyCoins}
  {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} {A : RealAdv P AdvQ AdvR LAdv} {pA : Polynomial ℕ}
  {Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv}
  {pZ : Polynomial ℕ}

/-- **The passive case at the polynomial budgets**: for an adversary with call budget `pA` and an
environment with call budget `pZ`, the real and ideal executions with no party corrupted, run on
`Z κ z` from `Z.init κ z`, differ on every event by at most `ε Q Q` plus the reduction's gap against
the key game, where `Q = (countPoly pA pZ).eval κ`. -/
theorem passiveCase_of_budgets {SReg : ℕ → Type} [∀ κ, Wires (SReg κ)]
    {simP : (κ : ℕ) → Simulator P (SReg κ)} {RReg : ℕ → Type} [∀ κ, Wires (RReg κ)]
    {R0P : (κ : ℕ) → Sender.SenderRed P (RReg κ)} {ε : ℕ → ℕ → ℝ}
    (h : PassiveCase P encS keyS simP R0P ε) (hA : A.PolyBounded pA)
    (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) (S : Set Bool) :
    |(((qExecMachine (batchOT P encS keyS) A κ ∅).run (Z κ z) (Z.init κ z)).toOuterMeasure
        S).toReal -
      (((qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (idealAdv A simP) κ ∅).run (Z κ z) (Z.init κ z)).toOuterMeasure S).toReal| ≤
      ε ((countPoly pA pZ).eval κ) ((countPoly pA pZ).eval κ) +
        |(((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0P κ).comp ((Sender.KeyGame P keyS).left κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure S).toReal -
          (((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0P κ).comp ((Sender.KeyGame P keyS).right κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure S).toReal| :=
  h AdvQ AdvR LAdv A κ (Z.Reg κ) Unit Bool (Z κ z) (Z.init κ z) S _ _
    (Final.mainCount_of_budgets hA hZ κ ∅ z) (Final.bindCount_of_budgets hA hZ κ ∅ z)

/-- **The passive case as an advantage bound**: the environment's advantage in telling the real
execution from the ideal one with no party corrupted is at most `ε Q Q` plus the reduction's gap
against the key game at the event `{true}`, where `Q = (countPoly pA pZ).eval κ`. -/
theorem passiveCase_qAdvantage_le {SReg : ℕ → Type} [∀ κ, Wires (SReg κ)]
    {simP : (κ : ℕ) → Simulator P (SReg κ)} {RReg : ℕ → Type} [∀ κ, Wires (RReg κ)]
    {R0P : (κ : ℕ) → Sender.SenderRed P (RReg κ)} {ε : ℕ → ℕ → ℝ}
    (h : PassiveCase P encS keyS simP R0P ε) (hA : A.PolyBounded pA)
    (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    (qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
        (idealAdv A simP) ∅ Z κ z : ℝ) ≤
      ε ((countPoly pA pZ).eval κ) ((countPoly pA pZ).eval κ) +
        |(((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0P κ).comp ((Sender.KeyGame P keyS).left κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal -
          (((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0P κ).comp ((Sender.KeyGame P keyS).right κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal| := by
  rw [qAdvantage, Final.coe_advantage_eq_abs_toOuterMeasure]
  exact passiveCase_of_budgets h hA hZ κ z {true}

/-- **The passive chain as an advantage bound, from its steps**: for an adversary with call budget
`pA` and an environment with call budget `pZ`, the environment's advantage in telling the real
execution from the ideal one with `simP`, with no party corrupted, is at most `εP S H Q Q` plus the
gap of the reduction `R0P` against the key game at the event `{true}`, where
`Q = (countPoly pA pZ).eval κ`. -/
theorem passiveCase_qAdvantage_le_of_steps (H : RowHiding P) (S : P.Sound)
    (hk : keyS.eval = P.keyLaw) (he : encS.eval = P.encLaw) (hfmt : HonestFormat P)
    (hO : OutOnto P)
    (h3 : EnvLeP P (POuter P encS keyS H (PCfg.h2 P)) (POuter P encS keyS H (PCfg.h3 P))
      (Fintype.card P.Row * (2 * H.τ)))
    (h4 : EnvEqP P (POuter P encS keyS H (PCfg.h3 P)) (POuter P encS keyS H (PCfg.h4 P)))
    (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    (qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
        (idealAdv A (fun _ => SimP.simP P encS H)) ∅ Z κ z : ℝ) ≤
      εP P S H ((countPoly pA pZ).eval κ) ((countPoly pA pZ).eval κ) +
        |(((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((Key.R0P P encS keyS H).comp ((Sender.KeyGame P keyS).left κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal -
          (((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((Key.R0P P encS keyS H).comp ((Sender.KeyGame P keyS).right κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal| :=
  passiveCase_qAdvantage_le
    (passiveCase_of_steps encS keyS H S hk he hfmt hO h3 h4) hA hZ κ z

end Budgets

/-! ### Both parties corrupted -/

section Both

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- **The both-corrupt case as an advantage**: with both parties corrupted, no environment tells
the real execution from the ideal one with `simB`; the advantage is `0`, for every adversary and
environment, with no budget. -/
theorem bothCase_qAdvantage (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} (A : RealAdv P AdvQ AdvR LAdv)
    (Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv)
    (κ : ℕ) (z : List Bool) :
    qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
        (idealAdv A (fun _ => SimP.simB P)) Finset.univ Z κ z = 0 := by
  rw [qAdvantage, qExec, qExec,
    SimP.bothCase P encS keyS AdvQ AdvR LAdv A κ (Z.Reg κ) Unit Bool (Z κ z) (Z.init κ z)]
  exact Game.advantage_self _

end Both

end QromOT.BatchOTq.Passive.Case
