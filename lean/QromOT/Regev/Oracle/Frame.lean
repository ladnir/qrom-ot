import QromOT.Efficiency.Oracle.Hash.Native
import QromOT.Regev.Encoding.Inputs

/-! # Identify the native key and dependent answer associated to each purpose -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.RegevGates

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT QromOT.BatchOTq FS.Growing CertifiedNetworkPorts CertifiedPartyUniform
open AuthenticatedLayout

def key (P : Params) : (i : ForeignSeed.Kind) → ForeignSeed.Arg P i → Key P
  | .inl d, x => ⟨.main,⟨d, x⟩⟩
  | .inr none, x => ⟨.bind, x⟩
  | .inr (some false), x => ⟨.first, x⟩
  | .inr (some true), x => ⟨.challenge, x⟩

def val (P : Params) : (i : ForeignSeed.Kind) → (x : ForeignSeed.Arg P i) →
    ForeignSeed.Result P i → Value (key P i x)
  | .inl _, _, y => y
  | .inr none, _, y => y
  | .inr (some false), _, y => y
  | .inr (some true), _, y => y

end QromOT.BatchOT.Global.RegevGates
