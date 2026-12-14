import QromOT.Efficiency.Sender.ControlReceive
import QromOT.Efficiency.Sender.ControlDeployPPT

/-! # Sender schedule on the actual mailbox encoding -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace QromOT.BatchOT.Global.CertifiedSenderControl

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkPorts CertifiedNetworkCodecs
open HonestQPTFrame HonestQPTState CertifiedPartyUniform SimQPT SimQPTExplicit
open Turing.MultiTapeTM ComputableInPolyTime
open CertifiedFixedCodec.PassiveSchedule (noMessage noMessage_exact)
open CertifiedFixedCodec (word_transfer)

variable {P : Params} {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tl : ∀ k, BitCode (H k).Tail}
  {X : Type} {e : X ↪ Word} {k : X → ℕ} {s : X → Word}

variable {Sid : Type} [Session Sid] (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
open HonestQPTReadWord
open HonestQPTField (Crypto)
open HonestQPTFirst (LocalWidths)
open QromOT.BatchOTq.Sender

variable (T : ∀ k, TapeFields (F k)) (R : ReadFields F sid) (A : HonestQPTField.Algebra F D)
  (B : Crypto F D T)


open CorruptSender
variable (draw : Decide D sid external)


open HonestQPTSchedule (header party contents header_lift party_lift deliver_exact read_exact inject_exact)

variable (start : First D sid external)

abbrev FirstPPT :=
  IsOraclePPTOn (encProd encUnary (encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits))))) encBits
    (fun p : ℕ × ℕ × Word × Word × Word × Word =>
      start p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)

abbrev FirstExact (d : ∀ k, Defaults (F k)) :=
  ∀ (j cap : ℕ) (pos : WirePos (ReceiverRuntime.W (F j) Sid)),
    (∀ i : ReceiverRuntime.Reg (F j) Sid, pos (.inl i) = i.val) →
    ∀ (m : SenderRuntime.Memory (F j)),
      start j cap (word (nonce (F j)) m.n) (word (keyTape (F j) (T j)) m.k)
        (word (realReply (F j) (D j)) m.fromSender) (state (T j) (D j) m) =
        result (T j) (D j) <$> lower D sid external j pos cap (senderFirst (d j) sid m)

def deliver (j cap : ℕ) (st : Word) : Program D sid external :=
  let a := inbox (T j) (D j) st
  if (phaseAt (T j) st).take 2 = [false,false] then
    start j cap (nonceAt (F j) st) (keysAt (T j) st) a st
  else if a.headD false then receive D sid external T R A B draw j cap st a
  else pure (idle (D j) st)

def run (j cap : ℕ) (q st : Word) : Program D sid external :=
  if header q = [false,true] then
    pure ((if party q then outbox (T j) (D j) st else inbox (T j) (D j) st) ++ st)
  else if header q = [false,false] then
    if party q then deliver D sid external T R A B draw start j cap st else pure (idle (D j) st)
  else if party q then pure (idle (D j) st)
  else
    let msg := tag [true] (contents (D j) q) (realReply (F j) (D j)).width
    receive D sid external T R A B draw j cap (save (T j) (D j) st msg) msg

theorem deliver_lift (W : WidthFields F T D H tl) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hd : DrawPPT D sid external draw) (hf : FirstPPT D sid external start)
    {cap : X → ℕ} (hk : ComputableInPolyTime k e encUnary) (hc : ComputableInPolyTime cap e encUnary)
    (hs : ComputableInPolyTime s e encBits) :
    IsOraclePPTOn e encBits (fun x => deliver D sid external T R A B draw start (k x) (cap x) (s x)) := by
  obtain ⟨n,r,p,a,_⟩ := project W hk hs
  unfold deliver
  refine IsOraclePPTOn.ite (decide_eq' (bitsTakeWithInput p (const 2)) (const [false,false]))
    (hf.preprocess (hk.prod (hc.prod (n.prod (r.prod (a.prod hs)))))) ?_
  refine IsOraclePPTOn.ite (condition := fun x => (inbox (T (k x)) (D (k x)) (s x)).headD false)
    ((headD false).comp a) (receive_lift D sid external T R A B draw W w wa hd hk hc hs a) ?_
  exact (bitsAppend ((bitsReplicate false).comp ((replyWidth W).comp hk)) hs).isOraclePPTOn

theorem run_lift (W : WidthFields F T D H tl) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hd : DrawPPT D sid external draw) (hf : FirstPPT D sid external start)
    {cap : X → ℕ} {q : X → Word} (hk : ComputableInPolyTime k e encUnary)
    (hc : ComputableInPolyTime cap e encUnary) (hq : ComputableInPolyTime q e encBits)
    (hs : ComputableInPolyTime s e encBits) :
    IsOraclePPTOn e encBits (fun x => run D sid external T R A B draw start (k x) (cap x) (q x) (s x)) := by
  obtain ⟨_,_,_,a,b⟩ := project W hk hs
  let poll := bitsAppend ((party_lift hq).ite b a) hs
  let empty := (bitsAppend ((bitsReplicate false).comp ((replyWidth W).comp hk)) hs).isOraclePPTOn
    (Operation := DeviceOperation ⊕ (imported D sid external).Channel)
  let head := header_lift hq
  unfold run
  refine IsOraclePPTOn.ite (decide_eq' head (const [false,true])) poll.isOraclePPTOn ?_
  refine IsOraclePPTOn.ite (decide_eq' head (const [false,false])) ?_ ?_
  · exact IsOraclePPTOn.ite (condition := fun x => party (q x)) (party_lift hq)
      (deliver_lift D sid external T R A B draw start W w wa hd hf hk hc hs) empty
  · refine IsOraclePPTOn.ite (condition := fun x => party (q x)) (party_lift hq) empty ?_
    let msg := tag_ppt (const [true]) (slice_lift hq (const 3) ((width_message W).comp hk))
      ((replyWidth W).comp hk)
    exact receive_lift D sid external T R A B draw W w wa hd hk hc (save_lift W hk hs msg) msg

theorem run_ppt (W : WidthFields F T D H tl) (w : FieldWidths F D T) (wa : LocalWidths F)
    (hd : DrawPPT D sid external draw) (hf : FirstPPT D sid external start) :
    CertifiedSenderControlDeploy.RunPPT D sid external (run D sid external T R A B draw start) := by
  let a := encProd encBits encBits
  let p := ComputableInPolyTime.snd encUnary (encProd encUnary a)
  let r := (ComputableInPolyTime.snd encUnary a).comp p
  exact run_lift D sid external T R A B draw start W w wa hd hf (ComputableInPolyTime.fst _ _)
    ((ComputableInPolyTime.fst _ _).comp p) ((ComputableInPolyTime.fst _ _).comp r)
    ((ComputableInPolyTime.snd _ _).comp r)

end QromOT.BatchOT.Global.CertifiedSenderControl
