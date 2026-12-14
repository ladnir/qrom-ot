import QromOT.Efficiency.Passive.AdvanceDispatch

/-! Unified dispatch for fresh and active passive simulator states. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTAdvance

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTFrame
open HonestQPTState (TapeFields)
open SimQPT (active passiveStage view fresh honestMemory WidthFields word_passiveFresh imported importedLend)
open SimQPTExplicit (Defaults passiveView passiveSchedule)
open CertifiedFixedCodec.PassiveSchedule (isRead isDeliver party)
open HonestQPTField (branch_lift)
open Turing.MultiTapeTM ComputableInPolyTime
open ReceiverRuntime (Schedule)

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {hide : ∀ k, RowHiding (F k)} {tail : ∀ k, BitCode (hide k).Tail}
  {Sid : Type} [Session Sid] (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

set_option maxHeartbeats 1800000 in
theorem wordMemory_ppt (w : FieldWidths F D T) (W : WidthFields F T D hide tail)
    (freshView : FreshView (D := D) sid external) (hfresh : FreshPPT sid external freshView)
    {X : Type} {enc : X ↪ Word} {k cap : X → ℕ} {s : X → Word} {read deliver sender : X → Bool}
    (hk : ComputableInPolyTime k enc encUnary) (hc : ComputableInPolyTime cap enc encUnary)
    (hread : ComputableInPolyTime read enc encBool) (hdeliver : ComputableInPolyTime deliver enc encBool)
    (hsend : ComputableInPolyTime sender enc encBool) (hs : ComputableInPolyTime s enc encBits)
    (hu : IsPPTOn encUnary encBits (fun k => word (choice (F k)) <$> ProbComp.uniform (F k).Choice))
    (hY : IsPPTOn encUnary encBits (fun k => word (pairs (F k) (D k)) <$> ProbComp.uniform (F k).Pairs)) :
    IsOraclePPTOn enc (encProd encBits encBits) (fun x =>
      wordMemory (T := T) (tail := tail) sid external freshView (k x) (cap x) (read x) (deliver x) (sender x) (s x)) := by
  let p := ComputableInPolyTime.fst enc encBits
  let v := ComputableInPolyTime.snd enc encBits
  let h0 := slice_lift hs (ComputableInPolyTime.const 1) ((SimQPT.width_passiveFresh W).comp hk)
  have hdraw := hfresh.preprocess (hk.prod (hc.prod h0))
  have hnext := wordAdvance_ppt sid external w (hk.comp p) (hc.comp p) (hread.comp p) (hdeliver.comp p)
    (hsend.comp p) (activeStart_lift w (hk.comp p) v) hu hY
  have hf : IsOraclePPTOn enc (encProd encBits encBits) (fun x => do
      let p ← freshView (k x) (cap x) (captureFresh (T (k x)) (D (k x)) (tail (k x)) (s x))
      wordAdvance D sid external (k x) (cap x) (read x) (deliver x) (sender x) (activeStart (D (k x)) p)) := by
    exact IsOraclePPTOn.bind_with hdraw hnext
  have ha := wordAdvance_ppt sid external w hk hc hread hdeliver hsend (captureActive_lift w hk hs) hu hY
  let hp := IsOraclePPTOn.ite (condition := fun x => (s x).headD false) (branch_lift hs) ha hf
  let x := ComputableInPolyTime.fst enc (encProd encBits encBits)
  let r := ComputableInPolyTime.snd enc (encProd encBits encBits)
  let reply := (ComputableInPolyTime.fst encBits encBits).comp r
  let mem := (ComputableInPolyTime.snd encBits encBits).comp r
  exact hp.map_with (f := fun (a : X) (r : Word × Word) => (true :: r.1,wrapActive (T (k a)) (D (k a)) (tail (k a)) r.2))
    ((bitsAppend (ComputableInPolyTime.const [true]) reply).prod (wrapActive_lift w W (hk.comp x) mem))

end QromOT.BatchOT.Global.PassiveQPTAdvance
