module

public import EchoOT.BatchOTq.Compact.Parallel

/-! # Parallel oracle budgets for the compact batch OT machines -/

public section
namespace EchoOT.BatchOTq.Compact.Parallel

export Cslib.Crypto.Protocols.UC.Quantum.QMachine.Parallel
  (init_bound left_bound right_bound isBounded_of_bounds isBounded)

end EchoOT.BatchOTq.Compact.Parallel
