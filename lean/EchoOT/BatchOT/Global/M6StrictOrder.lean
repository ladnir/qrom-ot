import EchoOT.BatchOT.Global.M6StrictDefault

/-! The simulator is free to search the deterministic enumeration of rows.
Changing this order does not affect either endpoint or any rate. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6StrictDefault

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.Computational
open EchoOT.BatchOTq Receiver.Rows AuthenticatedLayout M6Profile M6NetworkCodecs M6NetworkPorts
open EchoOT.BatchOT.M6Hash
open M6Sender (KeyReplyPort)
open M6SimQPTExplicit
open M6StrictInitFamily (defaults draw)
open Turing.MultiTapeTM DepWordInterface

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  {s : ℕ} {sidCode : Sid ↪ BitString s} {coords : ∀ k, Codecs (F k)} {port : KeyReplyPort F}
  (r : ReductionFields I D sid port sidCode coords) (d : ScalarDefaults I D sid r)

def ordered : Instances F where
  enc := I.enc
  key := I.key
  cfg k := { I.cfg k with
    rows := (List.finRange (Fintype.card (F k).Row)).map (F k).rowEnum.symm }
  hide := I.hide
  bad := I.bad
  valid k := { I.valid k with
    rows := by
      intro i
      exact List.mem_map.mpr ⟨(F k).rowEnum i, List.mem_finRange _, (F k).rowEnum.symm_apply_apply i⟩ }
  out := I.out

def orderedFields : ReductionFields (ordered I) D sid port sidCode coords :=
  { r with }

def orderedDefaults : ScalarDefaults (ordered I) D sid (orderedFields I D sid r) :=
  ⟨d.label, d.odd, d.salt, d.offset, d.encryption, d.outSalt, d.tail, d.message⟩

def orderedRates (rates : Rates I) : Rates (ordered I) :=
  ⟨rates.clip, rates.pos, rates.slack, rates.small, rates.honest, rates.sender, rates.receiver⟩

theorem same_realData : realData (ordered I) D sid (orderedFields I D sid r)
    (orderedDefaults I D sid r d) = realData I D sid r d := rfl

end EchoOT.BatchOT.Global.M6StrictDefault
