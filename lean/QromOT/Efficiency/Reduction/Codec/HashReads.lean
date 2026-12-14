import QromOT.Efficiency.Reduction.Codec.TableRead
import QromOT.Efficiency.Honest.Primitives

namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq AuthenticatedLayout CertifiedNetworkPorts
open HonestQPTField (VecWord)

variable {P : Params} {Sid : Type} [Session Sid] {X : Type}
variable (sid : Sid) (eval : X → List Bool → List Bool) (x : X) (tab : Sid → FixedTables.Tables P)
variable (exactEval : ∀ a : Key P, eval x (List.ofFn (encodeAddress sid a)) =
  List.ofFn (encodeAnswer (Sid := Sid) a (readTables tab (sid,a))))

include exactEval

set_option maxHeartbeats 1500000

theorem fixedFirst_exact (K : P.Flight1) :
    fixedRead sid .first eval x (GlobalLayout.addressBits P Sid) P.wb (word (flight1Code P) K) =
      VecWord P.wb ((tab sid).first K) :=
  fixedRead_exact (F := fun _ : Unit => P) sid (fun _ => eval x) (fun _ => tab) (fun _ => exactEval)
    () ⟨.first,K⟩ (code P.Flight1 K) (bitVecEquiv P.wb ((tab sid).first K)) rfl rfl

theorem fixedBind_exact (p : P.Packet) :
    fixedRead sid .bind eval x (GlobalLayout.addressBits P Sid) P.wb (word (packetCode P) p) =
      VecWord P.wb ((tab sid).bind p) :=
  fixedRead_exact (F := fun _ : Unit => P) sid (fun _ => eval x) (fun _ => tab) (fun _ => exactEval)
    () ⟨.bind,p⟩ (code P.Packet p) (bitVecEquiv P.wb ((tab sid).bind p)) rfl rfl

theorem fixedChallenge_exact (d h : BitVec P.wb) :
    fixedRead sid .challenge eval x (GlobalLayout.addressBits P Sid) P.seedCode.width
      (VecWord P.wb d ++ VecWord P.wb h) = word P.seedCode ((tab sid).challenge (d,h)) := by
  have hh : VecWord P.wb d ++ VecWord P.wb h = List.ofFn (code (FS.Digests P) (d,h)) := by
    change _ = word (((BitCode.bits P.wb).transfer (bitVecEquiv P.wb)).prod
      ((BitCode.bits P.wb).transfer (bitVecEquiv P.wb))) (d,h)
    exact (CertifiedPartyUniform.word_prod ((BitCode.bits P.wb).transfer (bitVecEquiv P.wb))
      ((BitCode.bits P.wb).transfer (bitVecEquiv P.wb)) (d,h)).symm
  rw [hh]
  exact fixedRead_exact (F := fun _ : Unit => P) sid (fun _ => eval x) (fun _ => tab) (fun _ => exactEval)
    () ⟨.challenge,(d,h)⟩ (code (FS.Digests P) (d,h)) (code P.Seed ((tab sid).challenge (d,h))) rfl rfl

end QromOT.BatchOT.Global.CertifiedFixedCodec
