import QromOT.Grouped.Certified.Family
import QromOT.Grouped.Certified.Codes.SimIdeal
import QromOT.Grouped.Certified.Instance.SetupAux.Entry

/-! # W4: ideal network raw and routed words

`rawIdeal` and `routedIdeal` are the W2b presentations at the entry code `setupEntry`,
the same code the setup port uses for programming batches, so the controller forwards
programming writes unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open FS.Growing FS.Growing.Regev Certified
open scoped Classical

def rawIdeal : RawPort idealNetwork := Wire.rawIdeal setupEntry
def routedIdeal : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (Sim.Back (shape k)))
    (RoutedNetR (OTOutput (batch k).Output) Sim.Reply)) := Wire.routedIdeal setupEntry

theorem rawIdeal_eq : rawIdeal = Wire.rawIdeal setupEntry := rfl
theorem routedIdeal_eq : routedIdeal = Wire.routedIdeal setupEntry := rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay