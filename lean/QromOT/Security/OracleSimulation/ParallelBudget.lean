module

public import QromOT.Security.OracleSimulation.Parallel

/-! # Parallel oracle budgets for the compact batch OT machines -/

public section
namespace QromOT.BatchOTq.Compact.Parallel

export Cslib.Crypto.Protocols.UC.Quantum.QMachine.Parallel
  (init_bound left_bound right_bound isBounded_of_bounds isBounded)

end QromOT.BatchOTq.Compact.Parallel
