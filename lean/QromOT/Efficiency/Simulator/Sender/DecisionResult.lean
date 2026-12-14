import QromOT.Efficiency.Reduction.Codec.PartyTags
import QromOT.Efficiency.Simulator.Sender.DecisionReads
import QromOT.Efficiency.Simulator.Sender.DecisionSearch

/-! Finish the sender decision after its adaptive reads and encode its output. -/
namespace QromOT.BatchOT.Global.SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTState HonestQPTField
open HonestQPTReadWord HonestQPTTags
open HonestQPTFirst (LocalWidths)
open HonestQPTFrame (FieldWidths)
open CertifiedPartyUniform Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {Sid : Type} [Session Sid]

def senderDrawCode (P : Params) (D : Fields P) : BitCode (FS.SenderReads.Result P) :=
  option (D.outSeed.prod (SimQPT.simFin P))

def decisionPasses (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (salt seed tags : Word) (checks : List (Word × Word)) (hist : List Word) : Bool :=
  (List.range (Fintype.card (F k).Check)).all (fun j =>
    plainTagCheck sid R A B I k j salt seed ((checks[j]?.getD ([],[]))).2 tags hist)

theorem decisionPasses_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (w : FieldWidths F D T) (wa : LocalWidths F)
    {X : Type} {enc : X ↪ Word} {k : X → ℕ} {salt seed tags : X → Word}
    {checks : X → List (Word × Word)} {hist : X → List Word}
    (hk : ComputableInPolyTime k enc encUnary) (hs : ComputableInPolyTime salt enc encBits)
    (hseed : ComputableInPolyTime seed enc encBits) (htags : ComputableInPolyTime tags enc encBits)
    (hcols : ComputableInPolyTime checks enc (encList (encProd encBits encBits)))
    (hh : ComputableInPolyTime hist enc (encList encBits)) :
    ComputableInPolyTime (fun x => decisionPasses sid R A B I (k x) (salt x) (seed x) (tags x) (checks x) (hist x))
      enc encBool := by
  let p := fst enc encUnary
  have label : ComputableInPolyTime (fun x : X × ℕ => ((checks x.1)[x.2]?.getD ([],[])).2)
      (encProd enc encUnary) encBits := by fun_prop
  have h := plainTagCheck_lift sid R A B I wa (hk.comp p) (snd enc encUnary)
    (hs.comp p) (hseed.comp p) label (htags.comp p) (hh.comp p)
  exact allWithInput (ComputableInPolyTime.range.comp (w.checks.comp hk)) h

def senderDrawFinish (ab u delta ys : Word) : Word :=
  true :: (ab ++ u ++ delta ++ ys)

theorem senderDrawFinish_exact (P : Params) (D : Fields P) (ab : P.OutSeed) (fin : Sender.SimFin P) :
    senderDrawFinish (word D.outSeed ab) (word (choice P) fin.u)
      (word P.labCode fin.D) (word (P.labCode.pi P.n) fin.ystar) =
    word (senderDrawCode P D) (some (ab,fin)) := by
  simp only [senderDrawFinish,senderDrawCode,CertifiedFixedCodec.senderOptionSome,SimQPT.simFin,
    CertifiedFixedCodec.word_transfer,Equiv.coe_fn_mk,word_prod,List.append_assoc]

theorem senderDrawCode_width (w : FieldWidths F D T) : HasWidth (fun k => senderDrawCode (F k) (D k)) :=
  width_option (width_prod w.outSeed (width_prod (width_pi (const 1) w.n)
    (width_prod w.label (width_pi w.label w.n))))

end QromOT.BatchOT.Global.SimQPTExplicit
