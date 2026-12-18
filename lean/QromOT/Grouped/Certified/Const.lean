import QromOT.Grouped.Certified.Reduces

/-! # W0: the constant-false dummy slot (STUB) -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open Cslib.Crypto.Protocols.UC.GlobalPort (Stamped Inside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (Request held)
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev
open scoped Classical NNReal
open Turing.MultiTapeTM

/-- T0: the dummy slot. -/
theorem reduces_const (c : ∀ k, Context k) :
    Reduces (fun k => wordTest k (fun _ => PMF.pure false) (c k)) := sorry

end QromOT.BatchOT.Grouped.Lattice.Certified
