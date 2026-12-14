import EchoOT.BatchOT.Global.M6DeckPassiveReady

/-! # Direct table reads during private preparation

This is a pointwise statement on arbitrary headers. It does not require a
well-formed polynomial or that initialization has already occurred.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace EchoOT.BatchOT.Global.M6Profile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open EchoOT.BatchOTq AuthenticatedLayout M6NetworkPorts M6NetworkBounds
open EchoOT.BatchOT.M6Hash
open M6Sender (KeyReplyPort Implementation)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  {s : ℕ} (sid : Sid) (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k))

open M6Fixed SessionRouting

def baseReader (k : ℕ) (w a : List Bool) :=
  List.ofFn (initialAnswer sidCode coords sid k w (BitString.ofList (GlobalLayout.addressBits (F k) Sid) a))

theorem baseReader_eq (k : ℕ) (w : List Bool) (x : Key (F k)) :
    baseReader sid sidCode coords k w (List.ofFn (encodeAddress sid x)) =
      List.ofFn (encodeAnswer (Sid := Sid) x
        (readTables (passiveTables sid sidCode coords k w) (sid,x))) := by
  simp only [baseReader, BitString.ofList_ofFn, initialAnswer, encoded_lookup,
    passiveTables, read_unpack]

end EchoOT.BatchOT.Global.M6Profile
