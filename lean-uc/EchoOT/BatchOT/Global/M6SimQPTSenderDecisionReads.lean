import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionVectorExact
import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionPlainTag
import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionReadBatch

/-! Header reads followed by an adaptive, canonical table-tag batch. -/
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact CorruptSender
open M6NetworkCodecs M6NetworkPorts M6HonestQPTState M6HonestQPTField M6HonestQPTTags
open M6HonestQPTAddrWord M6HonestQPTOrder M6HonestQPTReadWord M6HonestQPTRecord M6HonestQPTSparse
open M6HonestQPTFirst (LocalWidths)
open M6HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {Sid : Type} [Session Sid]

def decisionHeadAddrs (sid : Sid) (k : ℕ) (seed : Word) : List Word :=
  physicalBatch sid (GlobalLayout.addressBits (F k) Sid) [shared (F k),expansion (F k) seed,M6HonestQPTTags.tweak (F k) seed]

theorem decisionHeadAddrs_exact (sid : Sid) (k : ℕ) (seed : (F k).Seed) :
    decisionHeadAddrs (F := F) sid k (word (F k).seedCode seed) = (readOrder (decisionHeader seed)).map (keyWord sid) := by
  have h : decisionHeader seed = ([⟨.setupShared,()⟩,⟨.checkExp,seed⟩,⟨.tweakExp,seed⟩] : List (F k).Addr).toFinset := by
    ext x
    simp [decisionHeader]
  rw [h,← physicalBatch_exact,decisionHeadAddrs]
  congr 1
  simp only [List.map_cons,List.map_nil]
  rw [show shared (F k) = addrWord (⟨.setupShared,()⟩ : (F k).Addr) from addr_exact (F k) .setupShared (),
    show expansion (F k) (word (F k).seedCode seed) = addrWord (⟨.checkExp,seed⟩ : (F k).Addr) from addr_exact (F k) .checkExp seed,
    show M6HonestQPTTags.tweak (F k) (word (F k).seedCode seed) = addrWord (⟨.tweakExp,seed⟩ : (F k).Addr) from addr_exact (F k) .tweakExp seed]

theorem decisionHeadAddrs_lift (sid : Sid) (R : ReadFields F sid) (wa : LocalWidths F)
    {X : Type} {enc : X ↪ Word} {k : X → ℕ} {seed : X → Word}
    (hk : ComputableInPolyTime k enc encUnary) (hs : ComputableInPolyTime seed enc encBits) :
    ComputableInPolyTime (fun x => decisionHeadAddrs (F := F) sid (k x) (seed x)) enc (encList encBits) := by
  have hS := addr_lift .setupShared wa hk (const [])
  have hE := addr_lift .checkExp wa hk hs
  have hT := addr_lift .tweakExp wa hk hs
  exact physicalBatch_lift sid (R.addressWidth.comp hk)
    ((cons encBits).comp (hS.prod ((cons encBits).comp (hE.prod ((cons encBits).comp (hT.prod (const [])))))))

def decisionRoundTwo (sid : Sid) (A : Algebra F D) (I : CheckIndex F D) (k : ℕ) (salt seed : Word)
    (diffs : List Word) (checks : List (Word × Word)) : List Word :=
  physicalBatch sid (GlobalLayout.addressBits (F k) Sid)
    (((List.range (Fintype.card (F k).Check)).map fun j =>
      let label := ((checks[j]?.getD ([],[]))).2
      plainTagAddr A I k j salt seed label ::
        diffs.map (fun d => shiftedTagAddr A I k j salt seed label d)).flatten)

theorem decisionRoundTwo_lift (sid : Sid) (R : ReadFields F sid) (A : Algebra F D)
    (I : CheckIndex F D) (w : FieldWidths F D T) (wa : LocalWidths F)
    {X : Type} {enc : X ↪ Word} {k : X → ℕ} {salt seed : X → Word}
    {diffs : X → List Word} {checks : X → List (Word × Word)}
    (hk : ComputableInPolyTime k enc encUnary) (hs : ComputableInPolyTime salt enc encBits)
    (hseed : ComputableInPolyTime seed enc encBits) (hd : ComputableInPolyTime diffs enc (encList encBits))
    (hc : ComputableInPolyTime checks enc (encList (encProd encBits encBits))) :
    ComputableInPolyTime (fun x => decisionRoundTwo sid A I (k x) (salt x) (seed x) (diffs x) (checks x))
      enc (encList encBits) := by
  let E := encProd enc encUnary
  let p := fst enc encUnary
  let j := snd enc encUnary
  have label : ComputableInPolyTime (fun x : X × ℕ => ((checks x.1)[x.2]?.getD ([],[])).2) E encBits := by
    fun_prop
  let p' := fst E encBits
  have plain := plainTagAddr_lift A I wa (hk.comp p) j (hs.comp p) (hseed.comp p) label
  have shifted := shiftedTagAddr_lift A I wa (hk.comp (p.comp p')) (j.comp p')
    (hs.comp (p.comp p')) (hseed.comp (p.comp p')) (label.comp p') (snd E encBits)
  exact physicalBatch_lift sid (R.addressWidth.comp hk)
    ((flatten encBits).comp (mapWithInput (ComputableInPolyTime.range.comp (w.checks.comp hk))
      (f := fun x j => plainTagAddr A I (k x) j (salt x) (seed x) ((checks x)[j]?.getD ([],[])).2 ::
        (diffs x).map (fun d => shiftedTagAddr A I (k x) j (salt x) (seed x) ((checks x)[j]?.getD ([],[])).2 d))
      ((cons encBits).comp (plain.prod (mapWithInput (hd.comp p) shifted)))))

end EchoOT.BatchOT.Global.M6SimQPTExplicit
