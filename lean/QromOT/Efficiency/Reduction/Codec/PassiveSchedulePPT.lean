import QromOT.Efficiency.Reduction.Codec.PassiveScheduleWordsPPT

/-! Strict PPT for the actual typed passive scheduler on a prepared state. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedFixedCodec.PassiveSchedule

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Receiver.Rows Compact.PassiveReduction
open CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform HonestQPTFrame
open HonestQPTState (TapeFields)
open HonestQPTField (branch_lift)
open Turing.MultiTapeTM ComputableInPolyTime
open ReceiverRuntime (Schedule)

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {hide : ∀ j, RowHiding (F j)} {tail : ∀ j, BitCode (hide j).Tail}
  {matrix : ∀ j, BitCode (F j).RowPub}

set_option maxHeartbeats 1600000 in
theorem scheduleWord_lift (w : FieldWidths F D T) (v : FieldValidity F D T)
    (ht : UniformCode tail) (hm : UniformCode matrix)
    {X : Type} {enc : X ↪ Word} {k : X → ℕ} {read deliver sender : X → Bool} {z ready : X → Word}
    {draw : X → ProbComp (Word × Word)}
    (hk : ComputableInPolyTime k enc encUnary)
    (hread : ComputableInPolyTime read enc encBool) (hdeliver : ComputableInPolyTime deliver enc encBool)
    (hsend : ComputableInPolyTime sender enc encBool)
    (hz : ComputableInPolyTime z enc encBits) (hr : ComputableInPolyTime ready enc encBits)
    (hdraw : IsPPTOn enc (encProd encBits encBits) draw) :
    IsPPTOn enc (encProd encBits encBits) (fun x =>
      scheduleWord (T (k x)) (D (k x)) (tail (k x)) (matrix (k x)) (read x) (deliver x) (sender x)
        (z x) (ready x) (draw x)) := by
  let wi := (honestInnerWidth w v ht hm).comp hk
  let inner := bitsTakeWithInput hz wi
  let front := bitsDropWithInput hz wi
  let out := (realReply_width w).comp hk
  let empty := (bitsReplicate false).comp out
  let idle := (empty.prod hz).isPPTOn
  let poll := ((ComputableInPolyTime.ite hsend (readSender_lift w hk front) (readReceiver_lift w hk front)).prod hz).isPPTOn
  let tag := slice_lift front ((frontStageWidth w).comp hk) (ComputableInPolyTime.const 2)
  let stage (b : Word) := decide_eq' tag (ComputableInPolyTime.const b)
  let off := (frontPrefixWidth w).comp hk
  let present := branch_lift (slice_lift front off (ComputableInPolyTime.const 1))
  let keyOff := unary_add' off (ComputableInPolyTime.const 1)
  let kw := (flight1_width w).comp hk
  let keys := encodeMessage_ppt w hk (ComputableInPolyTime.const [false,false]) (slice_lift front keyOff kw)
  let ro := unary_add' (unary_add' (unary_add' keyOff kw) (w.digest.comp hk)) (w.seed.comp hk)
  let resp := encodeMessage_ppt w hk (ComputableInPolyTime.const [true,false])
    (slice_lift front ro ((flight4_width w).comp hk))
  let keyCache := updateFront_lift w hk (ComputableInPolyTime.const false) front (ComputableInPolyTime.const [true,false]) keys
  let respCache := updateFront_lift w hk (ComputableInPolyTime.const true) front (ComputableInPolyTime.const [false,true]) resp
  let keyResult := (keys.prod (bitsAppend inner keyCache)).isPPTOn
  let respResult := (resp.prod (bitsAppend inner respCache)).isPPTOn
  let p := ComputableInPolyTime.fst enc (encProd encBits encBits)
  let r := ComputableInPolyTime.snd enc (encProd encBits encBits)
  let warm := hdraw.map_with (f := fun x o =>
    warmFinish (T (k x)) (D (k x)) (tail (k x)) (matrix (k x)) (sender x)
      ((z x).drop (honestInner (F (k x)) (T (k x)) (D (k x)) (tail (k x)) (matrix (k x))).width) (ready x) o)
    (warmFinish_lift w v ht hm (hk.comp p) (hsend.comp p) (front.comp p) (hr.comp p) r)
  have hc := IsPPTOn.cond hread poll
    (IsPPTOn.cond (hdeliver.bool_and' present)
      (IsPPTOn.cond (stage [false,false]) (IsPPTOn.cond hsend idle keyResult)
        (IsPPTOn.cond (stage [true,false]) (IsPPTOn.cond hsend respResult idle) warm)) idle)
  refine hc.congr (fun x => ?_)
  simp only [scheduleWord,Function.comp_apply,decide_eq_true_eq]
  rfl

def isRead (q : Schedule P) : Bool := match q with | .read _ => true | _ => false
def isDeliver (q : Schedule P) : Bool := match q with | .deliver _ => true | _ => false
def party (q : Schedule P) : Fin 2 := match q with | .read i | .deliver i | .inject i _ => i

set_option maxHeartbeats 1500000 in
theorem scheduleHonest_ppt [∀ j, Nonempty (F j).Table]
    (w : FieldWidths F D T) (v : FieldValidity F D T) (ht : UniformCode tail) (hm : UniformCode matrix)
    {X : Type} {enc : X ↪ Word} {k : X → ℕ}
    (tab : ∀ x, FixedTables.Tables (F (k x))) (ch : ∀ x, CorruptSender.Lattice.Challenge (F (k x)))
    (q : ∀ x, Schedule (F (k x)))
    (z : ∀ x, FS.PassiveReads.Small (F (k x)) × State (hide (k x)))
    (hk : ComputableInPolyTime k enc encUnary)
    (hread : ComputableInPolyTime (fun x => isRead (q x)) enc encBool)
    (hdeliver : ComputableInPolyTime (fun x => isDeliver (q x)) enc encBool)
    (hsend : ComputableInPolyTime (fun x => decide (party (q x) = 0)) enc encBool)
    (hz : ComputableInPolyTime (fun x => word
      (honestPrefix (F (k x)) (T (k x)) (D (k x)) (tail (k x)) (matrix (k x))) ((z x).2,some (z x).1)) enc encBits)
    (hr : ComputableInPolyTime (fun x => word
      ((honestWrites (F (k x)) (matrix (k x))).prod (honestWarm (F (k x)) (D (k x))))
      (readyValue (hide (k x)) (tab x).main (tab x).bind (ch x) (z x).2)) enc encBits)
    (hdraw : IsPPTOn enc (encProd encBits encBits) (fun x =>
      warmResultWord (D (k x)) <$> warmNet (.deliver (party (q x)))
        (readyValue (hide (k x)) (tab x).main (tab x).bind (ch x) (z x).2).2)) :
    IsPPTOn enc (encProd encBits encBits) (fun x =>
      (fun ((a,v'),st') => (word (realReply (F (k x)) (D (k x))) a,
        word (honestPrefix (F (k x)) (T (k x)) (D (k x)) (tail (k x)) (matrix (k x))) (st',some v'))) <$>
          (CertifiedFixed.scheduleHonest (hide (k x)) (tab x) (ch x) (q x) (z x).1).run (z x).2) := by
  exact (scheduleWord_lift w v ht hm hk hread hdeliver hsend hz hr hdraw).congr (fun x =>
    congrArg ProbComp.eval (scheduleWord_exact (T (k x)) (D (k x)) (tail (k x)) (matrix (k x)) (tab x) (ch x) (q x) (z x).1 (z x).2))

end QromOT.BatchOT.Global.CertifiedFixedCodec.PassiveSchedule
