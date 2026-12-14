module

public import EchoOT.BatchOTq.Compact.Pair
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Parallel

/-! # Parallel oracle composition for the compact batch OT machines -/

public section
namespace EchoOT.BatchOTq.Compact.Parallel

export Cslib.Crypto.Protocols.UC.Quantum.QMachine.Parallel
  (Closed leftWires rightWires pair keepLeft keepRight below_deviceAt below_forward keepLeft_handle
    keepLeft_run keepRight_run congr)

end EchoOT.BatchOTq.Compact.Parallel
