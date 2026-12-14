import QromOT.Efficiency.Sampling.First
import QromOT.Efficiency.Reduction.Codec.HonestUniform

/-! # Building the passive test's two sets of row assignments -/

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

open QromOT.BatchOTq.Compact.PassiveReduction
variable {data : ∀ x, Writes (F (k x))}

theorem passive_rows (sid : Sid) (w : WriteFields F D)
    (t : FieldWidths F D T) (p : ChallengeCode matrix port)
    (hk : ComputableInPolyTime k enc encUnary)
    (hd : ComputableInPolyTime (fun x =>
      word (honestWrites (F (k x)) (matrix (k x))) (data x)) enc encBits) :
    ComputableInPolyTime (fun x =>
      encList (entryEnc (F (k x)) sid) (passiveFirst (data x))) enc encBits ∧
    ComputableInPolyTime (fun x =>
      encList (entryEnc (F (k x)) sid) (setupWrites (data x).ch (setupRows (F (k x)))))
      enc encBits := by
  let keys := fun j => both (F j).keyCode
  have hb : HasWidth (fun j => rows (F j) zmod2Code) := width_pi (const _) t.rows
  have hw : HasWidth keys := width_pi t.key (const 2)
  have hr : HasWidth (fun j => rows (F j) (keys j)) := width_pi hw t.rows
  simp only [honestWrites,word_transfer,Equiv.coe_fn_mk,CertifiedFixedCodec.word_prod] at hd
  obtain ⟨hn,h₁⟩ := splitAppend (by simp only [length_word]; exact (nonceWidth t).comp hk) hd
  obtain ⟨hbit,h₂⟩ := splitAppend (by simp only [length_word]; exact hb.comp hk) h₁
  obtain ⟨hK,hch⟩ := splitAppend (by simp only [length_word]; exact hr.comp hk) h₂
  refine ⟨?_,setup_ppt (ch := fun x => (data x).ch) sid w t p hk hch⟩
  refine nonce_write_ppt (n := fun x => (data x).n)
    (K := fun x => QromOT.BatchOTq.Passive.Key.selKeys (data x).b
      (fun i => ((data x).ch i).2) (data x).K) sid w t hk hn ?_
  intro a
  let j := fun r : X × ℕ => k r.1
  let i := fun r : X × ℕ => atRow (F (j r)) r.2
  have hj := hk.comp (fst enc encUnary)
  have bu := projectRow (k := k) (F := F) (f := fun x => (data x).b)
    (c := fun _ => zmod2Code) (t.rows.comp hk) (const _) hbit
  have kb := projectRow (k := k) (F := F) (f := fun x => (data x).K)
    (c := fun x => keys (k x)) (t.rows.comp hk) (hw.comp hk) hK
  have ka := projectPair (c := fun r => (F (j r)).keyCode)
    (f := fun r => (data r.1).K (i r)) (t.key.comp hj) kb a
  have hm := challengeRow (ch := fun x => (data x).ch) t p.width hk hch
  have pk := projectRight (c := fun r => matrix (j r)) (d := fun r => (F (j r)).keyCode)
    (v := fun r => (data r.1).ch (i r)) (p.width.comp hj) hm
  have ht := ComputableInPolyTime.decide_eq' (encB := encBits)
    (const (word zmod2Code a)) bu
  refine (ht.ite pk ka).of_enc_eq ?_
  intro r
  simp only [decide_eq_true_eq,Function.Embedding.apply_eq_iff_eq,
    QromOT.BatchOTq.Passive.Key.selKeys,i,j]
  split <;> rfl

end QromOT.BatchOT.Global.CertifiedRows
