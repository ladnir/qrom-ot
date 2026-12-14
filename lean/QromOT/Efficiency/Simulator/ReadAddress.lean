import QromOT.Efficiency.Simulator.Read
import QromOT.Efficiency.Execution.PartyUniformTagged

/-! # Encode a simulator setup address directly on its packed bit words -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SessionRouting GlobalLayout BasisGates
open Turing.MultiTapeTM ComputableInPolyTime

variable {P : Params} {Sid : Type} [Session Sid]

def addressHeader (s : Sid) (h : HashPort) : List Bool :=
  List.ofFn (Session.wire.enc s) ++ CertifiedPartyUniform.tagWord (portIndex h)

def packedReadAddress (s : Sid) (h : HashPort) (address : List Bool) (padding : ℕ) : List Bool :=
  addressHeader s h ++ address ++ List.replicate padding false

theorem encode_readAddress (s : Sid) (h : HashPort) (x : Word (h.inputBits P)) :
    List.ofFn (GlobalLayout.encode s h x) =
      packedReadAddress s h (List.ofFn x)
        (BitCode.supWidth portIndex (fun g => BitCode.bits (g.inputBits P)) - h.inputBits P) := by
  change List.ofFn (Fin.append (Session.wire.enc s)
    ((BitCode.taggedBy portIndex (fun g => BitCode.bits (g.inputBits P))).enc ⟨h,x⟩)) = _
  rw [BitCode.taggedBy_enc, List.ofFn_fin_append, List.ofFn_fin_append, CertifiedPartyUniform.ofFn_padBits]
  · simp only [packedReadAddress, addressHeader, List.append_assoc, CertifiedPartyUniform.tagWord, BitCode.bits,
      id_eq, Function.Embedding.coeFn_mk]
  · exact BitCode.le_supWidth portIndex (fun g => BitCode.bits (g.inputBits P)) h

theorem packedReadAddress_ppt {α : Type} {i : α ↪ List Bool} (s : Sid) (h : HashPort)
    {x : α → List Bool} {padding : α → ℕ}
    (hx : ComputableInPolyTime x i encBits) (hp : ComputableInPolyTime padding i encUnary) :
    ComputableInPolyTime (fun a => packedReadAddress s h (x a) (padding a)) i encBits :=
  bitsAppend (bitsAppend (const (addressHeader s h)) hx) ((bitsReplicate false).comp hp)

end QromOT.BatchOT.Global.SimQPT
