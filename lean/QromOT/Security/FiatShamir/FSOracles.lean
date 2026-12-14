import QromOT.Security.FiatShamir.Key.Tests
import QromOT.Security.OracleSimulation.KeyOracle

/-! # The four independent oracle domains of the FS reduction

Each domain accepts coherent queries on the caller's wires and classical reads.
The equivalence holds jointly, so a continuation can choose queries across
domains based on earlier replies. -/
noncomputable section
namespace QromOT.BatchOT.FS.Oracles
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open QromOT.BatchOTq.Compact (RunEq tableMain tableBind compressedMain compressedBind)
variable (P : Params)

abbrev firstEnc (_ : P.Flight1) := (bitVecEquiv P.wb).toEmbedding
abbrev seedEnc (_ : Digests P) := code P.Seed

abbrev firstTable := TableRO (fun _ : P.Flight1 => BitVec P.wb) (decode P.Flight1) (firstEnc P)
abbrev firstCompressed := CompressedRO (fun _ : P.Flight1 => BitVec P.wb) (decode P.Flight1) (firstEnc P)
abbrev seedTable [Nonempty P.Seed] := TableRO (fun _ : Digests P => P.Seed) (decode (Digests P)) (seedEnc P)
abbrev seedCompressed [Nonempty P.Seed] := CompressedRO (fun _ : Digests P => P.Seed) (decode (Digests P)) (seedEnc P)

theorem firstGate (F : P.Flight1 → BitVec P.wb) :
    typedTableAnswer (firstEnc P) (routedAddr (decode P.Flight1) (fun _ => false)) F =
      onBits (fun K => bitVecEquiv P.wb (F K)) := by
  rw [routedAddr_false]
  funext x; cases h : decode P.Flight1 x <;> simp [typedTableAnswer,onBits,h,firstEnc]

theorem challengeGate (H : Digests P → P.Seed) :
    typedTableAnswer (seedEnc P) (routedAddr (decode (Digests P)) (fun _ => false)) H =
      onBits (fun d => code P.Seed (H d)) := by
  rw [routedAddr_false]
  funext x; cases h : decode (Digests P) x <;> simp [typedTableAnswer,onBits,h,seedEnc]

abbrev twoTables [Nonempty P.Seed] := Compact.Parallel.pair (firstTable P) (seedTable P)
abbrev twoCompressed [Nonempty P.Seed] := Compact.Parallel.pair (firstCompressed P) (seedCompressed P)

theorem two_run [Nonempty P.Seed] : RunEq (twoCompressed P) (twoTables P) :=
  Compact.Parallel.congr (fun _ _ => run_compressed_eq_table (decode P.Flight1) (firstEnc P) _ _)
    (fun _ _ => run_compressed_eq_table (decode (Digests P)) (seedEnc P) _ _)

abbrev tables [Nonempty P.Table] [Nonempty P.Seed] :=
  Compact.Parallel.pair (Compact.Parallel.pair (tableMain P) (tableBind P)) (twoTables P)

abbrev compressed [Nonempty P.Table] [Nonempty P.Seed] :=
  Compact.Parallel.pair (Compact.Parallel.pair (compressedMain P) (compressedBind P)) (twoCompressed P)

theorem four_run [Nonempty P.Table] [Nonempty P.Seed] : RunEq (compressed P) (tables P) :=
  Compact.Parallel.congr (Compact.Parallel.congr (Compact.main_runEq P) (Compact.bind_runEq P)) (two_run P)

end QromOT.BatchOT.FS.Oracles
