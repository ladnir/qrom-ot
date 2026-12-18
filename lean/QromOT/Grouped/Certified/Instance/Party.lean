import QromOT.Grouped.Certified.Family
import QromOT.Grouped.Certified.Codes.WireParty

/-! # W4: party-port word presentation

The party port is the W2b presentation `Wire.party` (binary party codecs at the four-way
parameters; nothing is lent). Its normalization and lend card are `Wire.party_norm` and
`Wire.party_card`; its replies have width `2 + n k * n k` (`Wire.party_reply_le`). -/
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

def partyPort : PartyPort := Wire.party

theorem partyPort_eq : partyPort = Wire.party := rfl

end QromOT.BatchOT.Grouped.Lattice.FourWay