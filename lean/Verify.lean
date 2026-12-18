import Checks
import Lean

/-! Audit every imported OT and CSLib declaration, including private
and generated declarations. Fail the build on any other axiom. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut ot := 0
  let mut cs := 0
  let mut total := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let isOT := (`QromOT).isPrefixOf mod
    if isOT || (`CslibFrontier).isPrefixOf mod then
      if isOT then ot := ot + 1 else cs := cs + 1
      for name in data.constNames do
        for a in ← Lean.collectAxioms name do
          unless [`propext, `Classical.choice, `Quot.sound].contains a do
            throwError "Unexpected axiom {a} in {name}"
        total := total + 1
  unless ot > 0 && cs > 0 do throwError "Expected both OT and CSLib imports"
  IO.println s!"PASS {ot} OT and {cs} CSLib modules, {total} declarations"

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOT.Global QromOT.BatchOT.FS.Growing

#check @RegevInstance.gaussian_global_ot
#check @QromOT.regev_realizes_ot
#check @QromOT.BatchOT.Grouped.Lattice.FourWay.gaussian_global_four_way_ot
#check @QromOT.regev_realizes_four_way_ot
#check @QromOT.regev_realizes_four_way_ot_real
#print axioms RegevInstance.gaussian_global_ot
#print axioms QromOT.regev_realizes_ot
#print axioms QromOT.BatchOT.Grouped.Lattice.FourWay.gaussian_global_four_way_ot
#print axioms QromOT.regev_realizes_four_way_ot
#print axioms QromOT.regev_realizes_four_way_ot_real
#print axioms Regev.sampled_of_gaussian_lwe
#print axioms RegevRate.rates
#print axioms RegevInstance.publicWords
#print axioms RegevSampleAssembly.matrixLaw
#print axioms CertifiedStrictDefault.ledger
#print axioms CertifiedProfile.joint_budget

-- Instantiate the generic namespace as well. The width is fixed per deployment.
section
local instance (w : ℕ) : Session (BitString w) where
  wire := BitCode.bits w

#check fun (w : ℕ) (sid : BitString w)
  (hard : QuantumAdviceDecisionLWE n samples width Regev.gaussianNoise) =>
    QromOT.regev_realizes_ot sid hard

#check fun (w : ℕ) (sid : BitString w)
  (hard : QuantumAdviceDecisionLWE n samples width Regev.gaussianNoise) =>
    QromOT.regev_realizes_four_way_ot sid hard
end

-- Grouped reductions on the authenticated global oracle
#print axioms QromOT.BatchOT.Grouped.Shape.Encoding.global_reduction
#print axioms QromOT.BatchOT.Grouped.Shape.Encoding.binary_reduction
#print axioms QromOT.BatchOT.Grouped.Shape.Encoding.four_reduction
#print axioms QromOT.BatchOT.Grouped.Shape.Encoding.Decoding.decoding_bound

-- The grouped binary instance recovers the original correction estimate.
example (d : ℕ) : QromOT.BatchOT.Grouped.Walsh.correctionLoss Unit d =
    1 / (2 * Real.sqrt (2 ^ d)) := by
  simp only [QromOT.BatchOT.Grouped.Walsh.correctionLoss,
    QromOT.BatchOT.Grouped.Walsh.order,Fintype.card_unit,show (1:ℕ) ≠ 2 by decide,
    ↓reduceIte,Real.inv_rpow (by positivity : (0:ℝ) ≤ 2^d),← Real.sqrt_eq_rpow]
  simp [div_eq_mul_inv,mul_comm]

#check @QromOT.BatchOT.Grouped.Shape.Encoding.benchmark_reduction
-- Fourier correction, rank and finite Fiat–Shamir counts
#print axioms QromOT.BatchOT.Grouped.Walsh.dual_rank
#print axioms QromOT.BatchOT.Grouped.Walsh.passing_bound
#print axioms QromOT.BatchOT.Grouped.Walsh.four_loss
#print axioms QromOT.BatchOT.Grouped.FieldOutput.row
#print axioms QromOT.BatchOT.Grouped.FieldOutput.output128
#print axioms QromOT.BatchOT.Grouped.FieldOutput.output256
#print axioms QromOT.BatchOT.Grouped.Shape.Benchmark.rate
#print axioms QromOT.BatchOT.Grouped.Shape.Benchmark.query_cap
#print axioms QromOT.BatchOT.Grouped.Shape.Encoding.benchmark_sender
#print axioms QromOT.BatchOT.Grouped.Shape.Encoding.benchmark_sender_at_cap
#print axioms QromOT.BatchOT.Grouped.Shape.Encoding.benchmark_reduction

-- Four-way encryption and the actual Gaussian decision-LWE word tests
open QromOT.BatchOT.Grouped.Lattice in
#check @gaussian_execution
#print axioms QromOT.BatchOT.Grouped.Lattice.rowBound
#print axioms QromOT.BatchOT.Grouped.Lattice.both_tails
#print axioms QromOT.BatchOT.Grouped.Lattice.decoding
#print axioms QromOT.BatchOT.Grouped.Lattice.column_bound
#print axioms QromOT.BatchOT.Grouped.Lattice.context_polynomial
#print axioms QromOT.BatchOT.Grouped.Lattice.charge_negligible
#print axioms QromOT.BatchOT.Grouped.Lattice.residual_small
#print axioms QromOT.BatchOT.Grouped.Lattice.gaussian_reduction
#print axioms QromOT.BatchOT.Grouped.Lattice.gaussian_execution

-- Existence check for the generic oracle encoding. Rank is used only
-- in this check and carries no claim about circuit cost.
open QromOT.BatchOT.Grouped.Lattice in
example (k : ℕ) (Sid : Type) [Fintype Sid] : Nonempty ((shape k).Encoding Sid) :=
  ⟨QromOT.BatchOT.Grouped.Shape.Encoding.finite (shape k) Sid⟩

-- Concrete reductions
#print axioms QromOT.BatchOT.FS.Final.fourRound_reference_reduction
#print axioms QromOT.BatchOT.FS.Final.fourRound_compact_reduction

-- Interactive reductions
#print axioms QromOT.BatchOTq.Final.batchOT_realizes_batch169_compact_mlwe
#print axioms QromOT.BatchOTq.Final.Batch169.receiver169_compact_le
#print axioms QromOT.BatchOTq.Final.Batch169.sender169_compact_mlwe_le_div
#print axioms QromOT.BatchOTq.Final.Batch169.passive169_compact_mlwe_le_div
#print axioms QromOT.BatchOTq.Final.Batch169.both169_compact_eq_zero
