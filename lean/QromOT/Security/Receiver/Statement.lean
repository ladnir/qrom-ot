module

public import QromOT.Security.Receiver.World
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QueryCoupling

/-!
# The statement of the corrupt-receiver case

`ReceiverCase P encS keyS simR ε`: with the receiver corrupted, the real execution of
`batchOT P encS keyS` and the ideal execution of `fbatchOT P` with the adversary in front of the
simulator `simR` differ by at most `ε Qm Qb` on every event, for every adversary `A`, security
parameter `κ`, environment program `Z` and state `ρ` of its wires. `Qm` and `Qb` bound the coherent
main-table and packet-hash queries (`ro mainQuery`, `ro bindQuery`) of the environment's program
linked against the adversary, lifted past the party port: `((A.liftRight).host WZ).link Z`. These
are all coherent queries of the real execution, the environment's through the adversary included.

* Real side: `qExecMachine (batchOT P encS keyS) A κ {1}`.
* Ideal side: `qExecMachine ((fbatchOT P).toQ).toQProtocol (idealAdv A simR) κ {1}`, where
  `idealAdv A simR` is the adversary `A` composed with the simulator: register `A.Reg κ ⊕ SReg κ`,
  machine `(A κ C).comp (simR κ)`. cslib has no `QAdversary.comp`, so it is written here.

Both sides take the same `A` and the same `Z`: the environment's interface is
`execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR` with lending `Sum.elim (LP P) (LAdv κ)` on
both. The simulator is a variable; it is not written here.
-/

@[expose] public section

namespace QromOT.BatchOTq

open QromOT.BatchOT Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable (P : Params)

/-- The adversaries of the real execution of `batchOT`. -/
abbrev RealAdv (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) : Type 1 :=
  QExecAdversary 2 (BatchInput P) (OTOutput P.Output) (NetQ P) (NetR P) AdvQ AdvR (fun _ => LP P)
    (fun _ => LN P) LAdv

/-- The adversaries of the ideal execution of `fbatchOT`: the backdoor lends nothing. -/
abbrev IdealAdv (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) : Type 1 :=
  QExecAdversary 2 (BatchInput P) (OTOutput P.Output) OTBackdoor OTBackdoorReply AdvQ AdvR
    (fun _ => LP P) (fun _ _ => Empty) LAdv

/-- A simulator for the corrupt-receiver case, at one security parameter: it exports the routed
network port of `batchOT`, lending what `batchOT` lends, and imports the routed network port of
`fbatchOT`, whose backdoor lends nothing. -/
abbrev Simulator (SReg : Type) : Type 1 :=
  QMachine SReg (Sum.elim (LP P) (fun _ : OTBackdoor => Empty))
    (netSpec (RoutedNetQ 2 (BatchInput P) OTBackdoor)
      (RoutedNetR (OTOutput P.Output) OTBackdoorReply))
    (Sum.elim (LP P) (LN P))
    (netSpec (RoutedNetQ 2 (BatchInput P) (NetQ P)) (RoutedNetR (OTOutput P.Output) (NetR P)))

variable {P}

/-- The ideal adversary: the real adversary in front of the simulator. -/
def idealAdv {AdvQ AdvR : Type} {LAdv : ℕ → AdvQ → Type} {SReg : ℕ → Type}
    [∀ κ, Wires (SReg κ)] (A : RealAdv P AdvQ AdvR LAdv) (simR : (κ : ℕ) → Simulator P (SReg κ)) :
    IdealAdv P AdvQ AdvR LAdv where
  Reg κ := A.Reg κ ⊕ SReg κ
  machine κ C := (A κ C).comp (simR κ)

variable (P)

/-- The cost of a coherent main-table query on the routed interface of `batchOT`. -/
def mainCost : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P) → ℕ
  | .inr (.inr (.ro .mainQuery)) => 1
  | _ => 0

/-- The cost of a coherent packet-hash query on the routed interface of `batchOT`. -/
def bindCost : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P) → ℕ
  | .inr (.inr (.ro .bindQuery)) => 1
  | _ => 0

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- **The corrupt-receiver case**: with the receiver corrupted, the real execution of `batchOT` and
the ideal execution of `fbatchOT` with the adversary in front of `simR` differ by at most
`ε Qm Qb` on every event, where `Qm` and `Qb` bound the coherent main-table and packet-hash queries
of the environment's program linked against the adversary lifted past the party port. -/
def ReceiverCase (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) {SReg : ℕ → Type}
    [∀ κ, Wires (SReg κ)] (simR : (κ : ℕ) → Simulator P (SReg κ)) (ε : ℕ → ℕ → ℝ) : Prop :=
  ∀ (AdvQ AdvR : Type) (LAdv : ℕ → AdvQ → Type) (A : RealAdv P AdvQ AdvR LAdv) (κ : ℕ)
    (WZ : Type) [Wires WZ] (Ref : Type) [Fintype Ref] [DecidableEq Ref] (α : Type)
    (Z : ProbOracleComp (QPorts WZ (Sum.elim (LP P) (LAdv κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) AdvQ AdvR)) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) (S : Set α) (Qm Qb : ℕ),
    OracleComp.IsCostBounded (portCost (mainCost P))
      ((((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qm →
    OracleComp.IsCostBounded (portCost (bindCost P))
      ((((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host
        WZ).link Z) Qb →
    |(((qExecMachine (batchOT P encS keyS) A κ {1}).run Z ρ).toOuterMeasure S).toReal -
      (((qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (idealAdv A simR) κ {1}).run Z ρ).toOuterMeasure S).toReal| ≤ ε Qm Qb

end QromOT.BatchOTq
