import EchoOT.BatchOT.Global.AuthenticatedOT
import EchoOT.BatchOT.Global.AuthenticatedHops
import EchoOT.BatchOT.Global.GlobalOTAll
import EchoOT.BatchOT.Global.AuthHonestCost
import EchoOT.BatchOT.Global.AuthReceiverReplayCoupling
import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutedOracle.Sparse
import Lean

/-! Check all imported OT and CSLib modules, including generated declarations. -/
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

#print axioms EchoOT.BatchOT.Global.AuthenticatedOT.exists_simulator_all
#print axioms EchoOT.BatchOT.Global.AuthenticatedOT.simulator_bound
#print axioms EchoOT.BatchOT.Global.AuthNativeReceiver.trace_write_bound
#print axioms EchoOT.BatchOT.Global.AuthNativeReceiver.redirected_cost
#print axioms EchoOT.BatchOT.Global.AuthSender.trace_write_bound
#print axioms EchoOT.BatchOT.Global.AuthSender.redirected_cost
#print axioms EchoOT.BatchOT.Global.AuthenticatedHonest.simulator_noWrite
#print axioms EchoOT.BatchOT.Global.AuthenticatedBoth.exactExecution
#print axioms EchoOT.BatchOT.Global.AuthHonestLocal.honest_bound
#print axioms EchoOT.BatchOT.Global.AuthSender.per_context
#print axioms EchoOT.BatchOT.Global.AuthReceiverBound.distance_of_cost
#print axioms EchoOT.BatchOT.Global.AuthenticatedReceiver.receiver_salt_hops
