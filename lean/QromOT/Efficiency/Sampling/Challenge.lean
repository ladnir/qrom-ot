import QromOT.Efficiency.Sampling.Nonce
import QromOT.Efficiency.Reduction.Codec.Honest
import QromOT.Efficiency.Honest.Primitives

/-! # Reading the single matrix challenge from the test header -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedRows
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact AuthenticatedLayout CertifiedNetworkPorts CertifiedSetupWords
open Turing.MultiTapeTM ComputableInPolyTime CertifiedFixed
open HonestQPTOrder HonestQPTAddrWord HonestQPTRecord HonestQPTField
open SimQPT (mainWord encode_readAddress packedReadAddress_ppt)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {Sid : Type} [Session Sid] {F : ℕ → Params} {D : ∀ k, CertifiedNetworkCodecs.Fields (F k)}
    {X : Type} {enc : X ↪ List Bool} {k : X → ℕ}

open CertifiedPartyUniform HonestQPTState CertifiedFixedCodec
open QromOT.BatchOT.CorruptSender.Lattice

variable {matrix : ∀ k, BitCode (F k).RowPub}
  {port : CertifiedSender.KeyReplyPort F} {T : ∀ k, TapeFields (F k)}

/-- The reply layout uses the public row order. This is a representation
condition on the test, independent of the distribution of the challenge. -/
structure ChallengeCode (matrix : ∀ k, BitCode (F k).RowPub)
    (port : CertifiedSender.KeyReplyPort F) where
  width : HasWidth matrix
  norm : port.UniformNormalization
  layout : ∀ k ch, port.reply k .challenge ch = word (challenge (F k) (matrix k)) ch
  field : FieldCode matrix (fun k => valBits (F k) .setupRow)

theorem ChallengeCode.parsed (p : ChallengeCode matrix port)
    (hk : ComputableInPolyTime k enc encUnary) {st : X → List Bool}
    (hs : ComputableInPolyTime st enc encBits) :
    ComputableInPolyTime (fun x => word (challenge (F (k x)) (matrix (k x)))
      (parseHeader port (k x) (st x)).2) enc encBits := by
  have he := joinParsed_ppt port (k := k) (a := st) (m := fun _ => []) p.norm hk hs (const [])
  refine (ComputableInPolyTime.undelimit.comp he).of_enc_eq ?_
  intro x
  simp only [joinHeader,CertifiedPrefix.pack,encProd_apply,encBits_apply,Function.comp_apply,
    Encoding.undelimit_delimit_append,p.layout]

variable [∀ k, Nonempty (F k).Row]
  {ch : ∀ x, Challenge (F (k x))}

theorem challengeRow (t : HonestQPTFrame.FieldWidths F D T)
    (hm : HasWidth matrix)
    (hk : ComputableInPolyTime k enc encUnary)
    (hc : ComputableInPolyTime (fun x => word (challenge (F (k x)) (matrix (k x))) (ch x))
      enc encBits) :
    ComputableInPolyTime (fun p : X × ℕ =>
      word ((matrix (k p.1)).prod (F (k p.1)).keyCode)
        (ch p.1 (atRow (F (k p.1)) p.2))) (encProd enc encUnary) encBits :=
  projectRow (k := k) (F := F) (f := ch) (c := fun x => (matrix (k x)).prod (F (k x)).keyCode)
    (t.rows.comp hk) ((width_prod hm t.key).comp hk) hc

theorem setup_ppt (sid : Sid) (w : WriteFields F D)
    (t : HonestQPTFrame.FieldWidths F D T) (p : ChallengeCode matrix port)
    (hk : ComputableInPolyTime k enc encUnary)
    (hc : ComputableInPolyTime (fun x => word (challenge (F (k x)) (matrix (k x))) (ch x))
      enc encBits) :
    ComputableInPolyTime (fun x =>
      encList (entryEnc (F (k x)) sid) (setupWrites (ch x) (setupRows (F (k x))))) enc encBits := by
  let j := fun r : X × ℕ => k r.1
  let i := fun r : X × ℕ => atRow (F (j r)) r.2
  have hj := hk.comp (fst enc encUnary)
  have hv := projectLeft (c := fun r => matrix (j r)) (d := fun r => (F (j r)).keyCode)
    (v := fun r => ch r.1 (i r)) (p.width.comp hj) (challengeRow t p.width hk hc)
  apply encodeRows (F := fun x => F (k x)) sid
    (fun x y => ⟨(⟨.main,(⟨.setupRow,y⟩ : (F (k x)).Addr)⟩ : Key _),(ch x y).1⟩) (w.rows.comp hk)
  refine main_entry sid w hj (fun r => ⟨.setupRow,i r⟩) (fun r => (ch r.1 (i r)).1) ?_ ?_
  · refine (addr_lift .setupRow w.addr hj (indexAt w hk)).of_enc_eq ?_
    intro r
    exact congrArg encBits (addr_exact (F (j r)) .setupRow (i r)).symm
  · exact p.field.apply hj (y := fun r => (ch r.1 (i r)).1) hv

end QromOT.BatchOT.Global.CertifiedRows
