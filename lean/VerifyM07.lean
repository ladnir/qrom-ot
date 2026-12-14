import EchoOT.BatchOT.Global.M7Control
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
    let isOT := (`EchoOT).isPrefixOf mod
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
open EchoOT.BatchOT EchoOT.BatchOT.Global EchoOT.BatchOT.FS.Growing38

#check @M7.gaussian_global_ot
#check @M7.global_ot
#print axioms M7.gaussian_global_ot
#print axioms M7.global_ot
#print axioms Regev.sampled_of_gaussian_lwe
#print axioms M7Rate.rates
#print axioms M7.publicWords
#print axioms M7SampleAssembly.matrixLaw
#print axioms M6StrictDefault.ledger
#print axioms M6Profile.joint_budget

-- Instantiate the generic namespace as well. The width is fixed per deployment.
section
local instance (w : ℕ) : Session (BitString w) where
  wire := BitCode.bits w

#check fun (w : ℕ) (sid : BitString w)
  (hard : QuantumAdviceDecisionLWE n samples width Regev.gaussianNoise) =>
    M7.global_ot sid hard
end
