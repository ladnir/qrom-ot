import QromOT.Regev.Oracle.Coord
import QromOT.Efficiency.Simulator.ReadAddress
import QromOT.Efficiency.Honest.AddrWord

/-! # Canonical framing of every public oracle address -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.RegevGates

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT QromOT.BatchOTq FS.Growing CertifiedNetworkPorts CertifiedPartyUniform


open AuthenticatedLayout GlobalLayout

def header : ForeignSeed.Kind → List Bool
  | .inl d => tagWord (portIndex .main) ++ HonestQPTAddrWord.header d
  | .inr none => tagWord (portIndex .bind)
  | .inr (some false) => tagWord (portIndex .first)
  | .inr (some true) => tagWord (portIndex .challenge)

def frame (Sid : Type) [Session Sid] (P : Params) (i : ForeignSeed.Kind)
    (sw body : List Bool) : List Bool :=
  sw ++ header i ++ body ++ List.replicate (addressBits P Sid -
    (Session.wire (Sid := Sid)).width - (header i).length - (argCode P i).width) false

variable {P : Params} {Sid : Type} [Session Sid]

private theorem padded (s : Sid) (i : ForeignSeed.Kind) (x : ForeignSeed.Arg P i) :
    ∃ n, List.ofFn (encodeAddress s (key P i x)) =
      word Session.wire s ++ header i ++ word (argCode P i) x ++ List.replicate n false := by
  rcases i with d | (_ | (_ | _))
  · change ∃ n, List.ofFn (GlobalLayout.encode (P := P) s .main (code P.Addr ⟨d,x⟩)) = _
    rw [SimQPT.encode_readAddress]
    change ∃ n, SimQPT.packedReadAddress s .main (HonestQPTOrder.addrWord (P := P) ⟨d,x⟩) _ = _
    rw [← HonestQPTAddrWord.addr_exact]
    simp only [SimQPT.packedReadAddress, SimQPT.addressHeader, HonestQPTAddrWord.addr,
      HonestQPTFrame.tag, header, List.append_assoc, ← List.replicate_add]
    exact ⟨_,rfl⟩
  · change ∃ n, List.ofFn (GlobalLayout.encode (P := P) s .bind (code P.Packet x)) = _
    rw [SimQPT.encode_readAddress]
    exact ⟨_,rfl⟩
  · change ∃ n, List.ofFn (GlobalLayout.encode (P := P) s .first (code P.Flight1 x)) = _
    rw [SimQPT.encode_readAddress]
    exact ⟨_,rfl⟩
  · change ∃ n, List.ofFn (GlobalLayout.encode (P := P) s .challenge (code (FS.Digests P) x)) = _
    rw [SimQPT.encode_readAddress]
    exact ⟨_,rfl⟩

theorem frame_eq (s : Sid) (i : ForeignSeed.Kind) (x : ForeignSeed.Arg P i) :
    List.ofFn (encodeAddress s (key P i x)) =
      frame Sid P i (word Session.wire s) (word (argCode P i) x) := by
  obtain ⟨n, hn⟩ := padded s i x
  have h := congrArg List.length hn
  simp only [List.length_ofFn, List.length_append, length_word, List.length_replicate] at h
  rw [hn, frame, h]
  congr 2
  omega

end QromOT.BatchOT.Global.RegevGates
