import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionClass
import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionTags
import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionColumns

/-! Select the first odd row difference with a nonzero supported class. -/
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq CorruptSender
open M6NetworkCodecs M6NetworkPorts M6HonestQPTField M6HonestQPTTags
open M6HonestQPTReadWord
open M6HonestQPTFirst (LocalWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, M6HonestQPTState.TapeFields (F k)}
  {Sid : Type} [Session Sid]

/-- Column entries are shared across all candidate differences. -/
def classCandidate (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (salt seed tags delta : Word)
    (diffs : List Word) (checks : List (Word × Word)) (hist : List Word) : Bool :=
  branch (A.parity.run (k,delta)) &&
    maskedKernel (Fintype.card (F k).Row)
      ((List.range (Fintype.card (F k).Check)).map fun j =>
        let (col,label) := checks[j]?.getD ([],[])
        (col,!shiftedTagCheck sid R A B I k j salt seed label delta tags hist))
      (diffs.map fun d => decide (d = delta))

def classSelect (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (salt seed tags : Word)
    (diffs : List Word) (checks : List (Word × Word)) (hist : List Word) : Option Word :=
  diffs.find? (fun delta => classCandidate sid R A B I k salt seed tags delta diffs checks hist)

theorem classCandidate_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (w : M6HonestQPTFrame.FieldWidths F D T) (wa : LocalWidths F)
    {X : Type} {input : X ↪ Word} {k : X → ℕ} {salt seed tags delta : X → Word} {diffs hist : X → List Word}
    {checks : X → List (Word × Word)}
    (hk : ComputableInPolyTime k input encUnary) (hs : ComputableInPolyTime salt input encBits)
    (hseed : ComputableInPolyTime seed input encBits) (ht : ComputableInPolyTime tags input encBits)
    (hd : ComputableInPolyTime delta input encBits)
    (hl : ComputableInPolyTime diffs input (encList encBits))
    (hc : ComputableInPolyTime checks input (encList (encProd encBits encBits)))
    (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun x => classCandidate sid R A B I (k x) (salt x) (seed x) (tags x)
      (delta x) (diffs x) (checks x) (hist x)) input encBool := by
  let p := fst input encUnary
  let j := snd input encUnary
  have fields : ComputableInPolyTime (fun x : X × ℕ => (checks x.1)[x.2]?.getD ([],[]))
      (encProd input encUnary) (encProd encBits encBits) := by
    fun_prop
  have hcheck := shiftedTagCheck_lift sid R A B I wa (hk.comp p) j (hs.comp p) (hseed.comp p) fields.snd'
    (hd.comp p) (ht.comp p) (hh.comp p)
  have hr := mapWithInput (ComputableInPolyTime.range.comp (w.checks.comp hk))
    (f := fun x j => (((checks x)[j]?.getD ([],[])).1,
      !shiftedTagCheck sid R A B I (k x) j (salt x) (seed x) ((checks x)[j]?.getD ([],[])).2
        (delta x) (tags x) (hist x)))
    (fields.fst'.prod (bool_not.comp hcheck))
  have hm := bitsFlatten (mapWithInput hl (f := fun x d => [decide (d = delta x)])
    (bitsCons (decide_eq' (snd input encBits) (hd.comp (fst input encBits))) (const [])))
  have hm' : ComputableInPolyTime (fun x => (diffs x).map (fun d => decide (d = delta x))) input encBits := by
    refine hm.of_enc_eq ?_
    intro x
    congr 1
    induction diffs x with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.map_cons,List.flatten_cons,List.singleton_append]
      exact congrArg (List.cons _) ih
  exact (branch_lift (A.parity.lift hk hd)).bool_and'
    (maskedKernel_ppt.comp ((w.rows.comp hk).prod (hr.prod hm')))

theorem classSelect_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (w : M6HonestQPTFrame.FieldWidths F D T) (wa : LocalWidths F)
    {X : Type} {input : X ↪ Word} {k : X → ℕ} {salt seed tags : X → Word} {diffs hist : X → List Word}
    {checks : X → List (Word × Word)}
    (hk : ComputableInPolyTime k input encUnary) (hs : ComputableInPolyTime salt input encBits)
    (hseed : ComputableInPolyTime seed input encBits) (ht : ComputableInPolyTime tags input encBits)
    (hl : ComputableInPolyTime diffs input (encList encBits))
    (hc : ComputableInPolyTime checks input (encList (encProd encBits encBits)))
    (hh : ComputableInPolyTime hist input (encList encBits)) :
    ComputableInPolyTime (fun x => classSelect sid R A B I (k x) (salt x) (seed x) (tags x)
      (diffs x) (checks x) (hist x)) input (encOption encBits) := by
  let p := fst input encBits
  exact findWithInput hl (classCandidate_lift sid R A B I w wa (hk.comp p) (hs.comp p) (hseed.comp p)
    (ht.comp p) (snd input encBits) (hl.comp p) (hc.comp p) (hh.comp p))

end EchoOT.BatchOT.Global.M6SimQPTExplicit
