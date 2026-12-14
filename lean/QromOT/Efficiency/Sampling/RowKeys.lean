import QromOT.Efficiency.Sampling.Challenge
import QromOT.Efficiency.Reduction.Codec.SenderWords

/-! # Building the corrupt-sender test's first-flight assignments -/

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
open QromOT.BatchOT.CorruptSender.Lattice QromOT.BatchOT.FS.KeyMemory
open HonestQPTFrame (FieldWidths FieldValidity)
open SimQPT (nonce both)
variable {matrix : ∀ k, BitCode (F k).RowPub}
  {port : CertifiedSender.KeyReplyPort F} {T : ∀ k, TapeFields (F k)}
  [∀ k, Nonempty (F k).Row] {ch : ∀ x, Challenge (F (k x))}

theorem rowKeys (t : FieldWidths F D T) (p : ChallengeCode matrix port)
    (g : HonestQPTField.Crypto F D T)
    (hk : ComputableInPolyTime k enc encUnary)
    (hc : ComputableInPolyTime (fun x => word (challenge (F (k x)) (matrix (k x))) (ch x))
      enc encBits)
    {b : ∀ x, (F (k x)).Row → ZMod 2}
    {kc : ∀ x, (F (k x)).Row → (F (k x)).KeyCoins}
    (hb : ComputableInPolyTime (fun x => word (rows (F (k x)) zmod2Code) (b x)) enc encBits)
    (hkc : ComputableInPolyTime (fun x =>
      word (rows (F (k x)) (T (k x)).keygen) (kc x)) enc encBits)
    (a : ZMod 2) :
    ComputableInPolyTime (fun r : X × ℕ =>
      let i := atRow (F (k r.1)) r.2
      let y := ch r.1 i
      word (F (k r.1)).keyCode
        (if a = b r.1 i then (F (k r.1)).pubKey y.1 (kc r.1 i) else y.2))
      (encProd enc encUnary) encBits := by
  let j := fun r : X × ℕ => k r.1
  let i := fun r : X × ℕ => atRow (F (j r)) r.2
  have hj := hk.comp (fst enc encUnary)
  have hm := challengeRow t p.width hk hc
  have hr := projectLeft (c := fun r => matrix (j r)) (d := fun r => (F (j r)).keyCode)
    (v := fun r => ch r.1 (i r)) (p.width.comp hj) hm
  have hu := projectRight (c := fun r => matrix (j r)) (d := fun r => (F (j r)).keyCode)
    (v := fun r => ch r.1 (i r)) (p.width.comp hj) hm
  have ha := p.field.apply hj (y := fun r => (ch r.1 (i r)).1) hr
  have he := projectRow (k := k) (F := F) (f := kc) (c := fun x => (T (k x)).keygen)
    (t.rows.comp hk) (t.keygen.comp hk) hkc
  have hkey := g.pubKey.ppt.comp (hj.prod (ha.prod he))
  have hbit := projectRow (k := k) (F := F) (f := b) (c := fun _ => zmod2Code)
    (t.rows.comp hk) (const _) hb
  have ht := ComputableInPolyTime.decide_eq' (encB := encBits)
    (const (word zmod2Code a)) hbit
  refine (ht.ite hkey hu).of_enc_eq ?_
  intro r
  simp only [Function.comp_apply,decide_eq_true_eq,Function.Embedding.apply_eq_iff_eq]
  split
  · exact congrArg encBits (g.pubKey_exact (j r) (ch r.1 (i r)).1 (kc r.1 (i r))).symm
  · rfl

end QromOT.BatchOT.Global.CertifiedRows
