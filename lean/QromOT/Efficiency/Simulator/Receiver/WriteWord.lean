import QromOT.Efficiency.Sampling.PassiveSeed
import QromOT.Efficiency.Simulator.IdealStage

/-! # Uniform encoding of the receiver simulator's single binding write -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact SessionRouting AuthenticatedLayout CertifiedNetworkPorts CertifiedSetupWords
open HonestQPTAddrWord CertifiedPartyUniform
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] {P : Params}

def bindingWriteWord (P : Params) (sid : Sid) (p h : List Bool) : List Bool :=
  Encoding.delimit (place sid .bind (GlobalLayout.addressBits P Sid) p ++ h ++
    List.replicate (GlobalLayout.answerBits P - h.length) false)

theorem bindingWriteWord_eq (sid : Sid) (p : P.Packet) (h : BitVec P.wb) :
    bindingWriteWord P sid (word (packetCode P) p) (word (digestCode P) h) =
      encList (entryEnc P sid) (AuthenticatedForward.write (p,h)) := by
  unfold bindingWriteWord AuthenticatedForward.write
  rw [encList_cons]
  have ha := place_exact (P := P) sid .bind (code P.Packet p)
  change Encoding.delimit
    (place sid .bind (GlobalLayout.addressBits P Sid) (List.ofFn (code P.Packet p)) ++
      List.ofFn (bitVecEquiv P.wb h) ++ _) = Encoding.delimit _ ++ []
  rw [ha,List.append_nil]
  congr 1
  change _ = List.ofFn (Fin.append (encodeAddress sid (⟨.bind,p⟩ : Key P))
    (encodeAnswer (Sid := Sid) (⟨.bind,p⟩ : Key P) h))
  rw [List.ofFn_fin_append]
  have he : List.ofFn (GlobalLayout.pad (Sid := Sid) .bind (bitVecEquiv P.wb h)) =
      List.ofFn (bitVecEquiv P.wb h) ++ List.replicate (GlobalLayout.answerBits P - P.wb) false := by
    let n := GlobalLayout.answerBits P - P.wb
    let u := Fin.append (bitVecEquiv P.wb h) (fun _ : Fin n => false)
    have hle : P.wb ≤ GlobalLayout.answerBits P :=
      le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hw : P.wb + n = GlobalLayout.answerBits P := Nat.add_sub_of_le hle
    have eu : List.ofFn (GlobalLayout.pad (Sid := Sid) .bind (bitVecEquiv P.wb h)) =
        List.ofFn u := by
      change List.ofFn (fun i => u (Fin.cast hw.symm i)) = _
      apply List.ext_getElem
      · exact (List.length_ofFn.trans hw.symm).trans List.length_ofFn.symm
      · intro i hi hj
        simp only [List.getElem_ofFn]
        rfl
    rw [eu]
    simp only [u,List.ofFn_fin_append,List.ofFn_const,n]
  change _ = _ ++ List.ofFn (GlobalLayout.pad (Sid := Sid) .bind (bitVecEquiv P.wb h))
  rw [he, List.append_assoc]
  change _ ++ (List.ofFn (bitVecEquiv P.wb h) ++ List.replicate (GlobalLayout.answerBits P - (List.ofFn (bitVecEquiv P.wb h)).length) false) = _
  rw [List.length_ofFn]
  rfl
theorem bindingWriteWord_ppt {X : Type} {i : X ↪ List Bool} {F : ℕ → Params} {k : X → ℕ}
    (sid : Sid) (packet : (x : X) → (F (k x)).Packet) (digest : (x : X) → BitVec (F (k x)).wb)
    (ha : ComputableInPolyTime (fun x => GlobalLayout.addressBits (F (k x)) Sid) i encUnary)
    (hb : ComputableInPolyTime (fun x => GlobalLayout.answerBits (F (k x))) i encUnary)
    (hp : ComputableInPolyTime (fun x => word (packetCode (F (k x))) (packet x)) i encBits)
    (hh : ComputableInPolyTime (fun x => word (digestCode (F (k x))) (digest x)) i encBits) :
    ComputableInPolyTime
      (fun x => encList (entryEnc (F (k x)) sid) (AuthenticatedForward.write (packet x,digest x))) i encBits := by
  have haddr := place_lift sid .bind ha hp
  have hpad := (bitsReplicate false).comp (unary_sub' hb (length_bits.comp hh))
  exact (delimit.comp (bitsAppend (bitsAppend haddr hh) hpad)).of_enc_eq
    fun x => congrArg encBits (bindingWriteWord_eq sid (packet x) (digest x)).symm

end QromOT.BatchOT.Global.SimQPT
