/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module

public import CslibFrontier.Crypto.Protocols.UC.Quantum.PortBudget
public import EchoOT.BatchOTq.Receiver.Statement
public import EchoOT.BatchOTq.Sender.Statement
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Security

/-!
# The query counts of the corruption cases from the polynomial budgets

The corruption cases (`ReceiverCase`, `SenderCase`) take the counts `Qm` and `Qb` of coherent
main-table and packet-hash queries as hypotheses: port budgets `portCost (mainCost P)` and
`portCost (bindCost P)` of the environment's program linked against the adversary lifted past the
party port. The security notions see only the call budgets `A.PolyBounded pA` and
`Z.PolyBounded pZ`. Both port costs are at most `1` (`mainCost_le_one`, `bindCost_le_one`), so
`isCostBounded_portCost_exec` gives both counts as `Q = (countPoly pA pZ).eval κ`, and the
cases hold at `Q` for every environment with budget `pZ` and every adversary with budget `pA`.

## Main results

* `mainCost_le_one`, `bindCost_le_one`: every port call costs at most `1`.
* `mainCount_of_budgets`, `bindCount_of_budgets`: the count hypotheses of the cases at
  `(countPoly pA pZ).eval κ`.
* `receiverCase_of_budgets`, `senderCase_of_budgets`: the cases' event inequalities for an
  environment `Z` run from `Z.init κ z`, at `Q = (countPoly pA pZ).eval κ`.
* `receiverCase_qAdvantage_le`, `senderCase_qAdvantage_le`: the same as a bound on `qAdvantage`.
* `coe_advantage_eq_abs_toOuterMeasure`: the advantage of two `PMF Bool` is the absolute difference
  of their probabilities of `{true}` (generic; not batch-OT specific).
-/

public section

namespace EchoOT.BatchOTq.Final

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

/-! ### The advantage as an event difference -/

/-- **The advantage of two games is the difference of their probabilities of `{true}`**, as an
absolute value of real numbers. -/
theorem coe_advantage_eq_abs_toOuterMeasure (p q : Game) :
    (Game.advantage p q : ℝ) =
      |(p.toOuterMeasure {true}).toReal - (q.toOuterMeasure {true}).toReal| := by
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton]

/-! ### The port costs -/

variable (P : Params)

/-- **A main-table query costs at most one.** -/
theorem mainCost_le_one (q : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P)) :
    mainCost P q ≤ 1 := by
  unfold mainCost
  split <;> omega

/-- **A packet-hash query costs at most one.** -/
theorem bindCost_le_one (q : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P)) :
    bindCost P q ≤ 1 := by
  unfold bindCost
  split <;> omega

variable {P}

/-! ### The counts -/

section Counts

variable {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type}

/-- **The main-table count from the budgets**: the environment's program linked against the
adversary lifted past the party port makes main-table queries of cost at most
`(countPoly pA pZ).eval κ`. -/
theorem mainCount_of_budgets {A : RealAdv P AdvQ AdvR LAdv} {pA : Polynomial ℕ}
    (hA : A.PolyBounded pA)
    {Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv}
    {pZ : Polynomial ℕ} (hZ : Z.PolyBounded pZ) (κ : ℕ) (C : Finset (Fin 2)) (z : List Bool) :
    OracleComp.IsCostBounded (portCost (mainCost P))
      ((((A κ C).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) ((countPoly pA pZ).eval κ) :=
  isCostBounded_portCost_exec hA hZ (mainCost_le_one P) κ C z

/-- **The packet-hash count from the budgets**: the environment's program linked against the
adversary lifted past the party port makes packet-hash queries of cost at most
`(countPoly pA pZ).eval κ`. -/
theorem bindCount_of_budgets {A : RealAdv P AdvQ AdvR LAdv} {pA : Polynomial ℕ}
    (hA : A.PolyBounded pA)
    {Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv}
    {pZ : Polynomial ℕ} (hZ : Z.PolyBounded pZ) (κ : ℕ) (C : Finset (Fin 2)) (z : List Bool) :
    OracleComp.IsCostBounded (portCost (bindCost P))
      ((((A κ C).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        (Z.Reg κ)).link (Z κ z)) ((countPoly pA pZ).eval κ) :=
  isCostBounded_portCost_exec hA hZ (bindCost_le_one P) κ C z

end Counts

/-! ### The cases at the polynomial budgets -/

section Cases

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  {encS : ProbComp P.EncCoins} {keyS : ProbComp P.KeyCoins} {SReg : ℕ → Type}
  [∀ κ, Wires (SReg κ)] {ε : ℕ → ℕ → ℝ}
  {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} {A : RealAdv P AdvQ AdvR LAdv} {pA : Polynomial ℕ}
  {Z : QEnvironment 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR (fun _ => LP P) LAdv}
  {pZ : Polynomial ℕ}

/-- **The corrupt-receiver case at the polynomial budgets**: for an adversary with call budget
`pA` and an environment with call budget `pZ`, the real and ideal executions with the receiver
corrupted, run on `Z κ z` from `Z.init κ z`, differ on every event by at most `ε Q Q`, where
`Q = (countPoly pA pZ).eval κ`. -/
theorem receiverCase_of_budgets {simR : (κ : ℕ) → Simulator P (SReg κ)}
    (h : ReceiverCase P encS keyS simR ε) (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ)
    (κ : ℕ) (z : List Bool) (S : Set Bool) :
    |(((qExecMachine (batchOT P encS keyS) A κ {1}).run (Z κ z) (Z.init κ z)).toOuterMeasure
        S).toReal -
      (((qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (idealAdv A simR) κ {1}).run (Z κ z) (Z.init κ z)).toOuterMeasure S).toReal| ≤
      ε ((countPoly pA pZ).eval κ) ((countPoly pA pZ).eval κ) :=
  h AdvQ AdvR LAdv A κ (Z.Reg κ) Unit Bool (Z κ z) (Z.init κ z) S _ _
    (mainCount_of_budgets hA hZ κ {1} z) (bindCount_of_budgets hA hZ κ {1} z)

/-- **The corrupt-receiver case as an advantage bound**: the environment's advantage in telling
the real execution from the ideal one with the receiver corrupted is at most `ε Q Q`, where
`Q = (countPoly pA pZ).eval κ`. -/
theorem receiverCase_qAdvantage_le {simR : (κ : ℕ) → Simulator P (SReg κ)}
    (h : ReceiverCase P encS keyS simR ε) (hA : A.PolyBounded pA) (hZ : Z.PolyBounded pZ)
    (κ : ℕ) (z : List Bool) :
    (qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
        (idealAdv A simR) {1} Z κ z : ℝ) ≤
      ε ((countPoly pA pZ).eval κ) ((countPoly pA pZ).eval κ) := by
  rw [qAdvantage, coe_advantage_eq_abs_toOuterMeasure]
  exact receiverCase_of_budgets h hA hZ κ z {true}

variable [Nonempty P.RowPub]

/-- **The corrupt-sender case at the polynomial budgets**: for an adversary with call budget `pA`
and an environment with call budget `pZ`, the real and ideal executions with the sender corrupted,
run on `Z κ z` from `Z.init κ z`, differ on every event by at most `ε Q Q` plus the reduction's
gap against the key game, where `Q = (countPoly pA pZ).eval κ`. -/
theorem senderCase_of_budgets {simS : (κ : ℕ) → Simulator P (SReg κ)} {RReg : ℕ → Type}
    [∀ κ, Wires (RReg κ)] {R0 : (κ : ℕ) → Sender.SenderRed P (RReg κ)}
    (h : Sender.SenderCase P encS keyS simS R0 ε) (hA : A.PolyBounded pA)
    (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) (S : Set Bool) :
    |(((qExecMachine (batchOT P encS keyS) A κ {0}).run (Z κ z) (Z.init κ z)).toOuterMeasure
        S).toReal -
      (((qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (idealAdv A simS) κ {0}).run (Z κ z) (Z.init κ z)).toOuterMeasure S).toReal| ≤
      ε ((countPoly pA pZ).eval κ) ((countPoly pA pZ).eval κ) +
        |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0 κ).comp ((Sender.KeyGame P keyS).left κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure S).toReal -
          (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0 κ).comp ((Sender.KeyGame P keyS).right κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure S).toReal| :=
  h AdvQ AdvR LAdv A κ (Z.Reg κ) Unit Bool (Z κ z) (Z.init κ z) S _ _
    (mainCount_of_budgets hA hZ κ {0} z) (bindCount_of_budgets hA hZ κ {0} z)

/-- **The corrupt-sender case as an advantage bound**: the environment's advantage in telling the
real execution from the ideal one with the sender corrupted is at most `ε Q Q` plus the
reduction's gap against the key game at the event `{true}`, where `Q = (countPoly pA pZ).eval κ`. -/
theorem senderCase_qAdvantage_le {simS : (κ : ℕ) → Simulator P (SReg κ)} {RReg : ℕ → Type}
    [∀ κ, Wires (RReg κ)] {R0 : (κ : ℕ) → Sender.SenderRed P (RReg κ)}
    (h : Sender.SenderCase P encS keyS simS R0 ε) (hA : A.PolyBounded pA)
    (hZ : Z.PolyBounded pZ) (κ : ℕ) (z : List Bool) :
    (qAdvantage (batchOT P encS keyS)
        ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol A
        (idealAdv A simS) {0} Z κ z : ℝ) ≤
      ε ((countPoly pA pZ).eval κ) ((countPoly pA pZ).eval κ) +
        |(((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0 κ).comp ((Sender.KeyGame P keyS).left κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal -
          (((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0 κ).comp ((Sender.KeyGame P keyS).right κ))).run (Z κ z)
                (Z.init κ z)).toOuterMeasure {true}).toReal| := by
  rw [qAdvantage, coe_advantage_eq_abs_toOuterMeasure]
  exact senderCase_of_budgets h hA hZ κ z {true}

end Cases

end EchoOT.BatchOTq.Final
