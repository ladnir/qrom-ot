module

public import QromOT.Security.OracleSimulation.PassiveState
public import QromOT.Security.OracleSimulation.PassiveTables

/-! # The passive simulator with two compressed oracle backends -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOTq.Passive.SimP
  QromOT.BatchOTq.Receiver.Rows Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Sim (FQ FLend FSpec)

variable {P : Params} [Nonempty P.Table]

/-- The controller imports the ideal functionality and the protocol oracle. -/
abbrev PassivePorts (P : Params) (V : Type) :=
  QPorts V (Sum.elim (FLend P) (RO.lend P)) (FSpec P ⊕ₒ RO.reply P)

/-- Forward a functionality call to the left summand while preserving its lent wires. -/
def passF {V : Type} (q : QOp V ⊕ (Σ g : FQ P, FLend P g ↪ V)) :
    ProbOracleComp (PassivePorts P V) (QPorts V (FLend P) (FSpec P) q) :=
  match q with
  | .inl op => ProbOracleComp.query (spec := PassivePorts P V) (.inl op)
  | .inr ⟨g, e⟩ => ProbOracleComp.query (spec := PassivePorts P V) (.inr ⟨.inl g, e⟩)

abbrev PassiveQ (P : Params) := RoutedNetQ 2 (BatchInput P) (NetQ P)
abbrev PassiveL (P : Params) := Sum.elim (LP P) (LN P)
abbrev PassiveR (P : Params) := RoutedNetR (OTOutput P.Output) (NetR P)

/-- Run one warm activation. Deliveries invoke the audited classical control flow with a
table-free view. Coherent requests borrow the caller's wires for the independent backend. -/
noncomputable def passiveWarm (q : PassiveQ P) (s : PassiveSt P) :
    ProbOracleComp (PassivePorts P (Empty ⊕ PassiveL P q)) (PassiveR P × PassiveSt P) :=
  match q with
  | .inl _ => pure (.inl none, s)
  | .inr (.deliver i) => do
    let x ← ProbOracleComp.simulate passF
      (simNet (.deliver i) (s.attach dfltTable (fun _ => 0)))
    return (x.1, PassiveSt.erase x.2)
  | .inr (.read i) => pure (.inr (if i = 0 then s.sout else s.rout), s)
  | .inr (.inject _ _) => pure (.inr none, s)
  | .inr (.ro q) => do
    let _ ← ProbOracleComp.query (spec := PassivePorts P (Empty ⊕ LN P (.ro q)))
      (.inr ⟨.inr (q.toPort P), Function.Embedding.inr⟩)
    return (.inr none, s)

/-- Initialize the table-free view on first use. Later activations reuse the cached state. -/
noncomputable def passiveReady {V : Type} (H : RowHiding P) :
    PassiveCoins H ⊕ PassiveSt P → ProbOracleComp (PassivePorts P V) (PassiveSt P)
  | .inl c => PassiveSt.start <$> ProbOracleComp.simulate (liftImports (FLend P) (FSpec P))
      (readPassiveView H c.n c.ρ c.ab c.sc c.tl c.W)
  | .inr s => pure s

variable [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Retain the private coins on initialization and populate the transcript on the first call. -/
noncomputable def passiveController (encS : ProbComp P.EncCoins) (H : RowHiding P) :
    QMachine Empty (Sum.elim (FLend P) (RO.lend P)) (FSpec P ⊕ₒ RO.reply P) (PassiveL P)
      (netSpec (PassiveQ P) (PassiveR P)) where
  State := PassiveCoins H ⊕ PassiveSt P
  init := Sum.inl <$> passiveCoins encS H
  handle q s := do
    let v ← passiveReady H s
    let r ← passiveWarm q v
    return (r.1, .inr r.2)

/-- Install the oracle while keeping the ideal functionality accessible to the simulator. -/
noncomputable abbrev simPWith {O : Type} (B : Parallel.Closed O (RO.lend P) (RO.reply P))
    (encS : ProbComp P.EncCoins) (H : RowHiding P) : Simulator P (Empty ⊕ O) :=
  (passiveController encS H).comp (Parallel.keepRight B (FLend P) (FSpec P))

/-- The passive simulator with compressed main and binding registers. -/
noncomputable abbrev simPc (encS : ProbComp P.EncCoins) (H : RowHiding P) :=
  simPWith (protocolCompressed P) encS H

end QromOT.BatchOTq.Compact
