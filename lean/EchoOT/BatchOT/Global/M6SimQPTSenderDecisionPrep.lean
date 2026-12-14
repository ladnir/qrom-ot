import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionReads

/-! Compute and retain the sparse decision's shared row and check data. -/
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6HonestQPTField
open M6HonestQPTReadWord M6HonestQPTTags
open M6HonestQPTFirst (LocalWidths readLocal readLocal_lift)
open M6HonestQPTAddrWord
open M6HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {Sid : Type} [Session Sid]

abbrev DecisionPrep := Word × List Word × List (Word × Word)
abbrev decisionPrepEnc : DecisionPrep ↪ List Bool :=
  encProd encBits (encProd (encList encBits) (encList (encProd encBits encBits)))

def decisionPrep (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (k : ℕ) (keys bits seed packet : Word) (hist : List Word) : DecisionPrep :=
  let setup := readLocal sid R k hist (shared (F k))
  let tw := readLocal sid R k hist (M6HonestQPTTags.tweak (F k) seed)
  let expansion := readLocal sid R k hist (M6HonestQPTTags.expansion (F k) seed)
  let rs := decisionRowVector A B k keys bits packet setup tw
  let labels := (rs.map Prod.fst).flatten
  (labels,rs.map Prod.snd,checkColumns A B I k expansion labels)

theorem decisionPrep_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (w : FieldWidths F D T) (wa : LocalWidths F)
    {X : Type} {enc : X ↪ Word} {k : X → ℕ} {keys bits seed packet : X → Word} {hist : X → List Word}
    (hk : ComputableInPolyTime k enc encUnary) (hkeys : ComputableInPolyTime keys enc encBits)
    (hb : ComputableInPolyTime bits enc encBits) (hs : ComputableInPolyTime seed enc encBits)
    (hp : ComputableInPolyTime packet enc encBits) (hh : ComputableInPolyTime hist enc (encList encBits)) :
    ComputableInPolyTime (fun x => decisionPrep sid R A B I (k x) (keys x) (bits x) (seed x) (packet x) (hist x))
      enc decisionPrepEnc := by
  have setup := readLocal_lift sid R hk hh (addr_lift .setupShared wa hk (const []))
  have tw := readLocal_lift sid R hk hh (addr_lift .tweakExp wa hk hs)
  have exp := readLocal_lift sid R hk hh (addr_lift .checkExp wa hk hs)
  have rs := decisionRowVector_lift A B w hk hkeys hb hp setup tw
  have labels := bitsFlatten ((ComputableInPolyTime.map (fst encBits encBits)).comp rs)
  have diffs := (ComputableInPolyTime.map (snd encBits encBits)).comp rs
  exact labels.prod (diffs.prod (checkColumns_lift A B I w hk exp labels))

end EchoOT.BatchOT.Global.M6SimQPTExplicit
