import QromOT.Efficiency.Simulator.Sender.DecisionFirstWritePPT
import QromOT.Efficiency.Simulator.Sender.DecisionFirstWord

set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq BasisGates CertifiedNetworkCodecs CertifiedNetworkPorts HonestQPTState SimQPT CertifiedRows
open HonestQPTField (Crypto Word)
open HonestQPTReadWord HonestQPTAddrWord CertifiedPartyUniform
open HonestQPTFrame (FieldWidths tag_ppt message_width)
open HonestQPTFirst (LocalWidths)
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {T : ∀ k, TapeFields (F k)}

theorem senderStage_width (w : FieldWidths F D T) : HasWidth (fun k => senderStage (F k)) := by
  unfold senderStage
  apply width_tagged
  intro j
  fin_cases j
  · exact const 0
  · exact w.digest
  · exact width_prod (width_pi (const 1) w.n) (width_prod w.label (width_pi w.label w.n))
  · exact const 0

theorem senderFirstFinish_lift (w : FieldWidths F D T)
    {X : Type} {enc : X ↪ Word} {k : X → ℕ} {nonce keys inbox flight digest : X → Word}
    (hk : ComputableInPolyTime k enc encUnary)
    (hn : ComputableInPolyTime nonce enc encBits) (hs : ComputableInPolyTime keys enc encBits)
    (hi : ComputableInPolyTime inbox enc encBits)
    (hf : ComputableInPolyTime flight enc encBits) (hd : ComputableInPolyTime digest enc encBits) :
    ComputableInPolyTime (fun x => senderFirstFinish D (k x) (nonce x) (keys x) (inbox x) (flight x) (digest x)) enc encBits := by
  have m := tag_ppt (const [true]) (tag_ppt (const [false,false]) hf ((message_width w).comp hk))
    ((width_option (message_width w)).comp hk)
  have stage := tag_ppt (const [true,false]) hd ((senderStage_width D w).comp hk)
  exact bitsAppend (bitsAppend (bitsAppend (bitsAppend (bitsAppend m hn) hs) stage) hi) m

theorem senderFirstWord_lift (R : ReadFields F sid) (B : Crypto F D T) (W : WriteFields F D)
    (w : FieldWidths F D T) (wa : LocalWidths F)
    {X : Type} {enc : X ↪ Word} {k cap : X → ℕ} {nonce keys inbox mem : X → Word}
    (hk : ComputableInPolyTime k enc encUnary) (hc : ComputableInPolyTime cap enc encUnary)
    (hn : ComputableInPolyTime nonce enc encBits) (hK : ComputableInPolyTime keys enc encBits)
    (hi : ComputableInPolyTime inbox enc encBits) (hm : ComputableInPolyTime mem enc encBits) :
    IsOraclePPTOn enc encBits (fun x => senderFirstWord D sid external R B W (k x) (cap x) (nonce x) (keys x) (inbox x) (mem x)) := by
  let p := fst enc (encList encBits)
  have ht := senderReadBatch_ppt sid R _ (sender_fetchMain_ppt D sid external R) hk
    ((senderKeyAddresses_ppt sid R w wa).comp hk) (const [])
  have hK' := senderKeyWords_lift sid R B w wa (hk.comp p) (hK.comp p) (snd enc (encList encBits))
  have hput := firstInstallWord_lift sid W w R (hk.comp p) (hn.comp p) hK'
  have hok := networkWord_ppt D sid external encBool _ _ _
    (bitsCons (const true) (bitsCons (const true) hput)) (hc.comp p) routedInstall_ppt
  let E := encProd (encProd enc (encList encBits)) encBool
  let pr := p.comp (fst (encProd enc (encList encBits)) encBool)
  have hf := (PassiveQPT.firstKeys_lift D w hk hn).comp pr
  have aw := R.addressWidth.comp (hk.comp pr)
  have hread := receiver_read_word_ppt D sid external aw (R.answerWidth.comp (hk.comp pr))
    (w.digest.comp (hk.comp pr)) (place_lift sid .first aw hf)
  let pn := fst E encBits
  have hfinish := senderFirstFinish_lift D w (hk.comp (pr.comp pn)) (hn.comp (pr.comp pn))
    (hK.comp (pr.comp pn)) (hi.comp (pr.comp pn)) (hf.comp pn) (snd E encBits)
  have hquiet := bitsAppend ((bitsReplicate false).comp ((width_option (message_width w)).comp (hk.comp pr)))
    (hm.comp pr)
  let finish (pair : (X × List Word) × Bool) (d : Word) := senderFirstFinish D (k pair.1.1)
    (nonce pair.1.1) (keys pair.1.1) (inbox pair.1.1)
    (PassiveQPT.firstKeys (F (k pair.1.1)) (nonce pair.1.1)) d
  have hfin : ComputableInPolyTime (fun x => finish x.1 x.2) (encProd E encBits) encBits := hfinish
  have ok := hread.map_with (f := finish) hfin
  dsimp only [senderFirstWord]
  refine IsOraclePPTOn.bind_with ht ?_
  refine IsOraclePPTOn.bind_with hok ?_
  apply IsOraclePPTOn.ite (snd (encProd enc (encList encBits)) encBool)
  · apply ok.of_eq
    intro x
    simp only [finish, PassiveQPT.digestRead, map_eq_pure_bind, Function.comp_apply]
  · exact hquiet.isOraclePPTOn

end QromOT.BatchOT.Global.SimQPTExplicit
