import QromOT.Efficiency.Sampling.WriteCells

/-! # Ordered programming batches from uniform row projections -/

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

variable [∀ k, Nonempty (F k).Row]
    {f : ∀ x, (F (k x)).Flight1}
    {z : ∀ x, (F (k x)).Row → ZMod 2 → (F (k x)).Pad}
    {K : ∀ x, (F (k x)).Row → ZMod 2 → (F (k x)).Key}

theorem indexAt (w : WriteFields F D) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun p : X × ℕ =>
      word (rowCode (F (k p.1))) (atRow (F (k p.1)) p.2)) (encProd enc encUnary) encBits := by
  have hn := (w.rows.comp hk).comp (fst enc encUnary)
  have hj := snd enc encUnary
  have h := (unary_lt' hj hn).ite hj (const 0)
  refine (index_lift (indexWidth hn) h).of_enc_eq ?_
  intro p
  rw [← rowIndex_exact]
  simp only [atRow,Equiv.apply_symm_apply,Function.comp_apply,decide_eq_true_eq]

theorem encAppend {Y : Type} (c : Y ↪ List Bool) (l m : List Y) :
    encList c (l ++ m) = encList c l ++ encList c m := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.cons_append,encList_cons,ih,encList_cons,List.append_assoc]

theorem write_ppt (sid : Sid) (w : WriteFields F D)
    (hk : ComputableInPolyTime k enc encUnary)
    (ht : ComputableInPolyTime (fun p : X × ℕ =>
      word (F (k p.1)).keyCode (f p.1 (atRow (F (k p.1)) p.2)).1) (encProd enc encUnary) encBits)
    (hp : ∀ a, ComputableInPolyTime (fun p : X × ℕ =>
      word (F (k p.1)).padCode ((f p.1 (atRow (F (k p.1)) p.2)).2 a)) (encProd enc encUnary) encBits)
    (hz : ∀ a, ComputableInPolyTime (fun p : X × ℕ =>
      word (F (k p.1)).padCode (z p.1 (atRow (F (k p.1)) p.2) a)) (encProd enc encUnary) encBits)
    (hK : ∀ a, ComputableInPolyTime (fun p : X × ℕ =>
      word (F (k p.1)).keyCode (K p.1 (atRow (F (k p.1)) p.2) a)) (encProd enc encUnary) encBits) :
    ComputableInPolyTime (fun x =>
      encList (entryEnc (F (k x)) sid) (AuthSender.write (f x) (z x) (K x))) enc encBits := by
  have hi := indexAt w hk
  have hH (a : ZMod 2) := encodeRows (F := fun x => F (k x)) sid
    (fun x => hCell (f x) (z x) a) (w.rows.comp hk)
    (encodeH (i := fun p : X × ℕ => atRow (F (k p.1)) p.2) (f := fun p => f p.1)
      (z := fun p => z p.1) sid w a (hk.comp (fst enc encUnary)) hi ht hp (hz a))
  have hF (a : ZMod 2) := encodeRows (F := fun x => F (k x)) sid
    (fun x => fCell (f x) (z x) (K x) a) (w.rows.comp hk)
    (encodeF (i := fun p : X × ℕ => atRow (F (k p.1)) p.2) (f := fun p => f p.1)
      (z := fun p => z p.1) (K := fun p => K p.1) sid w a (hk.comp (fst enc encUnary))
      hi ht (hz a) (hK a))
  simp only [write_eq,encAppend]
  exact bitsAppend (bitsAppend (hH 0) (hH 1)) (bitsAppend (hF 0) (hF 1))

end QromOT.BatchOT.Global.CertifiedRows
