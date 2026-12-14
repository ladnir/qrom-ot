import EchoOT.BatchOT.Global.M6HashNative
import EchoOT.BatchOT.Global.M7FieldInputs

/-! # Identify the native key and dependent answer associated to each purpose -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M7Gates

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open EchoOT.BatchOT EchoOT.BatchOTq FS.Growing38 M6NetworkPorts M6PartyUniform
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

end EchoOT.BatchOT.Global.M7Gates
