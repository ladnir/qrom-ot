module

public import EchoOT.BatchOTq.Sender.Statement
public import EchoOT.BatchOT.Model.Sound

/-!
# The statements of the passive case and of the both-corrupt case

`PassiveCase P encS keyS simP R0P ε`: with no party corrupted (`C = ∅`), the real execution of
`batchOT P encS keyS` and the ideal execution of `fbatchOT P` with the adversary in front of the
simulator `simP` differ, on every event, by at most `ε Qm Qb` plus the advantage of the reduction
`R0P`, with the adversary lifted in front of it, against the 169-key game `KeyGame P keyS` (the game
of the sender case). `Qm` and `Qb` bound the coherent main-table and packet-hash queries of
`((A κ ∅).liftRight …).host WZ).link Z`, as in `SenderCase` (`Sender/Statement.lean`), with `{0}`
replaced by `∅`. `R0P`'s type is `Sender.SenderRed P (RReg κ)` (decision P3); the passive round
P1(c) instantiates it at register `Empty`, as the sender's `R0` (audit B2).

`εP S H Qm Qb = S.decFail + |Row| · 2τ + 2 Qm / √|{Δ // π Δ = 1}|` is the plan's bound. `Qb` is
unused; it is kept so that the four case statements have one shape (decision P1).

`BothCase P encS keyS simB`: with both parties corrupted (`C = univ`, that is `{0, 1}`), the real
and the ideal executions with `simB` are equal.

## Main definitions

* `εP`, `PassiveCase`, `BothCase`.
-/

@[expose] public section

namespace EchoOT.BatchOTq.Passive

open EchoOT.BatchOT EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)

variable (P : Params)

/-- **The error of the passive case**: decoding failure, two tails per row, and the oracle step
(`2 Qm / √|{Δ // π Δ = 1}|`). The packet-hash count `Qb` is unused (decision P1). -/
noncomputable def εP (S : P.Sound) (H : RowHiding P) (Qm _Qb : ℕ) : ℝ :=
  S.decFail + Fintype.card P.Row * (2 * H.τ) +
    2 * (Qm : ℝ) / √(Fintype.card {Δ : P.L // P.π Δ = 1} : ℝ)

variable [Nonempty P.RowPub] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- **The passive case**: with no party corrupted, the real execution of `batchOT` and the ideal
execution of `fbatchOT` with the adversary in front of `simP` differ, on every event, by at most
`ε Qm Qb` plus the gap of the adversary, lifted past the party port, in front of the reduction `R0P`
composed with the two worlds of `KeyGame P keyS`. `Qm` and `Qb` bound the coherent main-table and
packet-hash queries of the environment's program linked against the lifted adversary. -/
def PassiveCase (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) {SReg : ℕ → Type}
    [∀ κ, Wires (SReg κ)] (simP : (κ : ℕ) → Simulator P (SReg κ)) {RReg : ℕ → Type}
    [∀ κ, Wires (RReg κ)] (R0P : (κ : ℕ) → Sender.SenderRed P (RReg κ)) (ε : ℕ → ℕ → ℝ) :
    Prop :=
  ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    (WZ : Type) [Wires WZ] (Ref : Type) [Fintype Ref] [DecidableEq Ref] (α : Type)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) (Qm Qb : ℕ),
    OracleComp.IsCostBounded (portCost (mainCost P))
      ((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qm →
    OracleComp.IsCostBounded (portCost (bindCost P))
      ((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qb →
    |(((qExecMachine (batchOT P encS keyS) A κ ∅).run Z ρ).toOuterMeasure S).toReal -
      (((qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (idealAdv A simP) κ ∅).run Z ρ).toOuterMeasure S).toReal| ≤
      ε Qm Qb +
        |(((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0P κ).comp ((Sender.KeyGame P keyS).left κ))).run Z ρ).toOuterMeasure S).toReal -
          (((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
              ((R0P κ).comp ((Sender.KeyGame P keyS).right κ))).run Z ρ).toOuterMeasure S).toReal|

/-- **The both-corrupt case**: with both parties corrupted, the real execution of `batchOT` and the
ideal execution of `fbatchOT` with the adversary in front of `simB` are equal, for every
environment program and every state of its wires. -/
def BothCase (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) {SReg : ℕ → Type}
    [∀ κ, Wires (SReg κ)] (simB : (κ : ℕ) → Simulator P (SReg κ)) : Prop :=
  ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    (WZ : Type) [Wires WZ] (Ref : Type) [Fintype Ref] [DecidableEq Ref] (α : Type)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit),
    (qExecMachine (batchOT P encS keyS) A κ Finset.univ).run Z ρ =
      (qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (idealAdv A simB) κ Finset.univ).run Z ρ

/-- `{0, 1}` is every party. -/
theorem both_eq_univ : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide

end EchoOT.BatchOTq.Passive
