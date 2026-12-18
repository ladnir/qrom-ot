import QromOT.Grouped.Certified.Family
import QromOT.Grouped.Certified.Codes.WireReal

/-! # W4: real network raw and routed words

`rawReal` and `routedReal` are the W2b presentations `Wire.rawReal` and `Wire.routedReal`;
their reply caps are `Wire.rawReal_reply_le` and `Wire.routedReal_reply_le` (common cap
`Wire.replyCap`, polynomially bounded by `Wire.replyCap_poly`). -/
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

def rawReal : RawPort realNetwork := Wire.rawReal
def routedReal : DepWordInterface (fun k => netSpec
    (RoutedNetQ 2 (BatchInput (batch k)) (shape k).Schedule)
    (RoutedNetR (OTOutput (batch k).Output) (Option (shape k).Message))) := Wire.routedReal

theorem rawReal_eq : rawReal = Wire.rawReal := rfl
theorem routedReal_eq : routedReal = Wire.routedReal := rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay