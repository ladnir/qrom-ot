module

public import QromOT.Security.OracleSimulation.SimB
public import QromOT.Security.OracleSimulation.Common
public import QromOT.Security.OracleSimulation.Placement

/-! # The both-corrupt simulator with two routed oracle machines -/

@[expose] public section

namespace QromOT.BatchOTq.Compact

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Passive.SimP
open QromOT.BatchOTq.Receiver.Sim (FLend FSpec)
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable (P : Params)

/-- Closed implementation of the routed main oracle's ports. -/
abbrev MainOracle (O : Type) := QMachine O (fun _ : Empty => Empty) OracleSpec.empty
  (Port.Lend (X := P.Addr) (bits P.Addr) P.w) (Port.Reply P.Val)

/-- Closed implementation of the routed binding oracle's ports. -/
abbrev BindOracle (O : Type) := QMachine O (fun _ : Empty => Empty) OracleSpec.empty
  (Port.Lend (X := P.Packet) (bits P.Packet) P.wb) (Port.Reply (fun _ => BitVec P.wb))

theorem mainNonempty [Nonempty P.Table] : ∀ x : P.Addr, Nonempty (P.Val x) :=
  fun x => ⟨Classical.ofNonempty (α := P.Table) x⟩

noncomputable abbrev mainDecEq : ∀ x : P.Addr, DecidableEq (P.Val x) :=
  fun _ => Classical.decEq _

noncomputable abbrev tableMain [Nonempty P.Table] : MainOracle P Empty :=
  letI := mainNonempty P
  letI := mainDecEq P
  TableRO P.Val (decode P.Addr) (mainEnc P)

noncomputable abbrev tableBind : BindOracle P Empty :=
  TableRO (fun _ => BitVec P.wb) (decode P.Packet) (bindEnc P)

noncomputable abbrev compressedMain [Nonempty P.Table] : MainOracle P (ROWires P.Addr P.w) :=
  letI := mainNonempty P
  letI := mainDecEq P
  CompressedRO P.Val (decode P.Addr) (mainEnc P)

noncomputable abbrev compressedBind : BindOracle P (ROWires P.Packet P.wb) :=
  CompressedRO (fun _ => BitVec P.wb) (decode P.Packet) (bindEnc P)

export Cslib.Crypto.Protocols.UC.Quantum (deviceAt)

variable {P} {OA OB : Type}

/-- The two-slot simulator forwards coherent queries to independent backends. Each backend
operates on its own private register and the lent wires. -/
noncomputable def simPair (A : MainOracle P OA) (B : BindOracle P OB) : Simulator P (OA ⊕ OB) where
  State := Slots P × A.State × B.State
  init := do
    let a ← A.init
    let b ← B.init
    return (⟨none, none⟩, a, b)
  handle
    | .inl _ => fun s => pure (.inl none, s)
    | .inr (.deliver _) => fun s => pure (.inr none, s)
    | .inr (.read i) => fun s => pure (.inr (if i = 0 then s.1.sout else s.1.rout), s)
    | .inr (.inject i m) => fun s =>
      pure (.inr none,
        (if i = 0 then { s.1 with sout := some m } else { s.1 with rout := some m }, s.2))
    | .inr (.ro .mainQuery) => fun s => do
      let a ← ProbOracleComp.simulate (deviceAt (L := FLend P) (E := FSpec P)
        (Function.Embedding.sumMap Function.Embedding.inl (Function.Embedding.refl _)))
        ((A.handle (.query (fun _ => false))).run s.2.1)
      return (.inr none, s.1, a.2, s.2.2)
    | .inr (.ro .bindQuery) => fun s => do
      let b ← ProbOracleComp.simulate (deviceAt (L := FLend P) (E := FSpec P)
        (Function.Embedding.sumMap Function.Embedding.inr (Function.Embedding.refl _)))
        ((B.handle (.query (fun _ => false))).run s.2.2)
      return (.inr none, s.1, s.2.1, b.2)

variable (P) [Nonempty P.Table]

/-- The table implementation of the both-corrupt simulator. -/
noncomputable abbrev simBt := simPair (tableMain P) (tableBind P)

/-- The compressed implementation of the both-corrupt simulator. -/
noncomputable abbrev simBc := simPair (compressedMain P) (compressedBind P)

/-- The simulator performs a single coherent gate per activation. Both compressed databases
start empty and the classical initialization is deterministic. -/
theorem simBc_isBounded : (simBc P).IsBounded 1 := by
  refine ⟨OracleComp.IsCostBounded.pure _ _, ?_⟩
  intro q s
  rcases q with p | q
  · exact .pure _ _
  · cases q with
    | deliver _ => exact .pure _ _
    | read _ => exact .pure _ _
    | inject _ _ => exact .pure _ _
    | ro c =>
      cases c <;> exact ((OracleComp.IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono
        (by omega)

end QromOT.BatchOTq.Compact
