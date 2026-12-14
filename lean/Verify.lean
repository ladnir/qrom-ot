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
#print axioms RegevInstance.gaussian_global_ot
#print axioms QromOT.regev_realizes_ot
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
end

-- Concrete reductions
#print axioms QromOT.BatchOT.FS.Final.fourRound_reference_reduction
#print axioms QromOT.BatchOT.FS.Final.fourRound_compact_reduction

-- Interactive reductions
#print axioms QromOT.BatchOTq.Final.batchOT_realizes_batch169_compact_mlwe
#print axioms QromOT.BatchOTq.Final.Batch169.receiver169_compact_le
#print axioms QromOT.BatchOTq.Final.Batch169.sender169_compact_mlwe_le_div
#print axioms QromOT.BatchOTq.Final.Batch169.passive169_compact_mlwe_le_div
#print axioms QromOT.BatchOTq.Final.Batch169.both169_compact_eq_zero
