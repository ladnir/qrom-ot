import EchoOT.BatchOT.Global.M6SimQPTSenderDecisionDraw
import EchoOT.BatchOT.Global.M6HonestQPTTagCheckPPT

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact BasisGates M6NetworkCodecs M6NetworkPorts M6HonestQPTState
open M6HonestQPTField (Algebra Crypto Word)
open M6HonestQPTTags (CheckIndex packetSalt packetSalt_lift packetCt packetCt_lift formatOK)
open M6HonestQPTReadWord
open M6HonestQPTFirst (LocalWidths)
open M6SimQPT (imported)
open M6HonestQPTFrame (FieldWidths)
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {T : ∀ k, TapeFields (F k)}

theorem formatOK_lift (B : Crypto F D T) (w : FieldWidths F D T)
    {X : Type} {enc : X ↪ Word} {k : X → ℕ} {packet : X → Word}
    (hk : ComputableInPolyTime k enc encUnary) (hp : ComputableInPolyTime packet enc encBits) :
    ComputableInPolyTime (fun x => formatOK B (k x) (packet x)) enc encBool := by
  let p := fst enc encUnary
  exact allWithInput (ComputableInPolyTime.range.comp (w.rows.comp hk))
    (B.format.ppt.comp ((hk.comp p).prod (packetCt_lift w (hk.comp p) (snd enc encUnary) (hp.comp p))))

theorem senderDrawDecisionWord_lift (R : ReadFields F sid) (A : Algebra F D) (B : Crypto F D T)
    (I : CheckIndex F D) (w : FieldWidths F D T) (wa : LocalWidths F)
    (corr : IsPPTOn encUnary encBits (fun k => word (choice (F k)) <$> ProbComp.uniform (F k).Choice))
    {X : Type} {enc : X ↪ Word} {k : X → ℕ} {keys bits seed packet tags ab : X → Word}
    (hk : ComputableInPolyTime k enc encUnary)
    (hK : ComputableInPolyTime keys enc encBits) (hb : ComputableInPolyTime bits enc encBits)
    (hs : ComputableInPolyTime seed enc encBits) (hp : ComputableInPolyTime packet enc encBits)
    (ht : ComputableInPolyTime tags enc encBits) (ha : ComputableInPolyTime ab enc encBits) :
    IsOraclePPTOn enc encBits (fun x =>
      senderDrawDecisionWord D sid external R A B I (k x) (keys x) (bits x) (seed x) (packet x) (tags x) (ab x)) := by
  let H := encList encBits
  let p := fst enc H
  let get := snd enc H
  have hfetch := sender_fetchMain_ppt D sid external R
  have he := senderReadBatch_ppt sid R _ hfetch hk (decisionHeadAddrs_lift sid R wa hk hs) (const [])
  have hprep := decisionPrep_lift sid R A B I w wa (hk.comp p) (hK.comp p) (hb.comp p) (hs.comp p) (hp.comp p) get
  have salt := packetSalt_lift w hk hp
  have hreads := decisionRoundTwo_lift sid R A I w wa (hk.comp p) (salt.comp p) (hs.comp p)
    hprep.snd'.fst' hprep.snd'.snd'
  have ht2 := senderReadBatch_ppt sid R _ hfetch (hk.comp p) hreads get
  let p₂ := fst (encProd enc H) H
  let x := p.comp p₂
  let hist := snd (encProd enc H) H
  let chk := hprep.snd'.snd'.comp p₂
  let ds := hprep.snd'.fst'.comp p₂
  let lab := hprep.fst'.comp p₂
  have hp' := formatOK_lift D B w (hk.comp x) (hp.comp x)
  have ht' := decisionPasses_lift sid R A B I w wa (hk.comp x) (salt.comp x) (hs.comp x) (ht.comp x) chk hist
  have pick := classSelect_lift sid R A B I w wa (hk.comp x) (salt.comp x) (hs.comp x) (ht.comp x) ds chk hist
  have delta := optionGetDWithInput pick (A.zero_ppt.comp (hk.comp x))
  have ys := decisionOut_lift A B w (hk.comp x) (ha.comp x) lab
  let q := fst (encProd (encProd enc H) H) encBits
  have hy := bitsCons (const true)
    (bitsAppend (bitsAppend (bitsAppend (ha.comp (x.comp q)) (snd (encProd (encProd enc H) H) encBits))
      (delta.comp q)) (ys.comp q))
  let prep := fun t : X × List Word => decisionPrep sid R A B I (k t.1) (keys t.1) (bits t.1)
    (seed t.1) (packet t.1) t.2
  let endWord := fun p : (X × List Word) × List Word => fun corr =>
    senderDrawFinish (ab p.1.1) corr
      ((classSelect sid R A B I (k p.1.1) (packetSalt (F (k p.1.1)) (packet p.1.1))
        (seed p.1.1) (tags p.1.1) (prep p.1).2.1 (prep p.1).2.2 p.2).getD (A.zero (k p.1.1)))
      (decisionOut A B (k p.1.1) (ab p.1.1) (prep p.1).1)
  let out := ((corr.preprocess (hk.comp x)).isOraclePPTOn
    (Operation := DeviceOperation ⊕ (imported D sid external).Channel)).map_with (f := endWord) hy
  have no := ((bitsReplicate false).comp ((senderDrawCode_width w).comp (hk.comp x))).isOraclePPTOn
    (Operation := DeviceOperation ⊕ (imported D sid external).Channel)
  dsimp only [senderDrawDecisionWord]
  apply IsOraclePPTOn.bind_with he
  apply IsOraclePPTOn.bind_with ht2
  apply IsOraclePPTOn.ite (hp'.bool_and' ht')
  · apply out.of_eq
    intro x
    simp only [endWord, prep, bind_pure_comp, Function.comp_def]
  · exact no

end EchoOT.BatchOT.Global.M6SimQPTExplicit
