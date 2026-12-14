import QromOT.Efficiency.Reduction.Codec.WarmSendPPT

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
namespace QromOT.BatchOT.Global.CertifiedFixedCodec

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedNetworkCodecs CertifiedNetworkPorts CertifiedPartyUniform
open HonestQPTState (TapeFields)
open HonestQPTField (Algebra)
open HonestQPTFrame Turing.MultiTapeTM ComputableInPolyTime

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}

theorem warmRecvWord_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {s : X → WarmWords}
    {drawChoice : X → ProbComp Word} {msg : X → Word}
    (w : FieldWidths F D T)
    (hk : ComputableInPolyTime k i encUnary) (hs : WarmWordPPT i s)
    (hm : ComputableInPolyTime msg i encBits) (hd : IsPPTOn i encBits drawChoice) :
    IsPPTOn i (encProd encBits encBits)
      (fun x => warmRecvWord (D (k x)) (drawChoice x) (s x) (msg x)) := by
  let widths := warmWidths w
  let v := warmView_lift w hk hs.view
  let tag (p j : Fin 6) :=
    (decide_eq' (bitsTakeWithInput hs.rPhase (const 3)) (const (tagWord p))).bool_and' (warmFlightHas_lift j hm)
  let selected := (headD false (encA := encBool)).comp hs.choice
  let hasMsgs := (headD false (encA := encBool)).comp hs.msgs
  let f3 := warmSetRecv_lift widths hk hs 2 (warmFlightPack_lift widths hk 2 v.seed)
  let p := fst i encBits
  let draw := snd i encBits
  let r := hs.comp p
  let corr := bitsCons (const true) draw
  have hp : WarmWordPPT (encProd i encBits) (fun x : X × Word => {s x.1 with corr := true :: x.2}) :=
    ⟨r.view,corr,r.pad,r.choice,r.msgs,r.rPhase,r.sPhase,r.rOut,r.sOut⟩
  let c := bitsDropWithInput hs.choice (const 1)
  let correction := warmXorWord_lift w (hk.comp p) (c.comp p) draw
  let f5 := warmSetRecv_lift widths (hk.comp p) hp 3
    (warmFlightPack_lift widths (hk.comp p) 4 (bitsAppend (v.outSeed.comp p) correction))
  have hfive := (warmDrawOpt_lift hd hs.corr).map_with (f := fun a p =>
    warmSetRecv (D (k a)) {s a with corr := true :: p} 3
      (warmFlightPack (D (k a)) 4 (warmViewOutSeed (D (k a)) (s a).view ++
        warmXorWord (F (k a)) ((s a).choice.drop 1) p))) f5
  let out := warmSelectWord_lift w hk (bitsDropWithInput hs.msgs (const 1)) c
  let done := warmRPhasePack_lift widths hk 4 out
  let doneWord x := warmRPhasePack (D (k x)) 4
    (warmSelectWord (F (k x)) (D (k x)) ((s x).msgs.drop 1) ((s x).choice.drop 1))
  have hdone : WarmWordPPT i (fun x => {s x with rPhase := doneWord x}) :=
    ⟨hs.view,hs.corr,hs.pad,hs.choice,hs.msgs,done,hs.sPhase,hs.rOut,hs.sOut⟩
  let idle := warmIdle_lift widths hk hs
  let fin := idle.fst'.prod hdone.pack
  refine (IsPPTOn.cond (tag 1 1) f3.isPPTOn
    (IsPPTOn.cond ((tag 2 3).bool_and' selected) hfive
      (IsPPTOn.cond ((tag 3 5).bool_and' (selected.bool_and' hasMsgs)) fin.isPPTOn
        idle.isPPTOn))).congr fun x => ?_
  simp only [warmRecvWord,Function.comp_apply,decide_eq_true_eq,Bool.and_eq_true,and_assoc]
  split <;> try rfl
  split <;> try rfl
  simp [bind_pure_comp]

theorem warmDeliverWord_lift {X : Type} {i : X ↪ Word} {k : X → ℕ} {st : X → Word}
    {sender : X → Bool} {drawPairs drawChoice : X → ProbComp Word}
    (A : Algebra F D) (w : FieldWidths F D T)
    (hk : ComputableInPolyTime k i encUnary) (hs : ComputableInPolyTime st i encBits)
    (hb : ComputableInPolyTime sender i encBool)
    (hp : IsPPTOn i encBits drawPairs) (hc : IsPPTOn i encBits drawChoice) :
    IsPPTOn i (encProd encBits encBits)
      (fun x => warmDeliverWord A (k x) (drawPairs x) (drawChoice x) (sender x) (st x)) := by
  let state x := WarmWords.read (D (k x)) (st x)
  have hr : WarmWordPPT i state := warmRead_lift w hk hs
  let widths := warmWidths w
  let v := warmView_lift w hk hr.view
  have hsend : IsPPTOn i (encProd encBits encBits)
      (fun x => warmSendWord A (k x) (drawPairs x) (state x) (state x).rOut) :=
    warmSendWord_lift A w hk hr hr.rOut hp
  have hrecv : IsPPTOn i (encProd encBits encBits)
      (fun x => warmRecvWord (D (k x)) (drawChoice x) (state x) (state x).sOut) :=
    warmRecvWord_lift w hk hr hr.sOut hc
  have htest : ComputableInPolyTime
      (fun x => decide ((state x).rPhase.take 3 = tagWord (0 : Fin 6))) i encBool :=
    decide_eq' (bitsTakeWithInput hr.rPhase (const 3)) (const (tagWord (0 : Fin 6)))
  have hstart : IsPPTOn i (encProd encBits encBits)
      (fun x => pure (warmSetRecv (D (k x)) (state x) 1
        (warmFlightPack (D (k x)) 0 (warmViewF1 (D (k x)) (state x).view)))) :=
    (warmSetRecv_lift widths hk hr 1 (warmFlightPack_lift widths hk 0 v.keys)).isPPTOn
  apply (IsPPTOn.cond hb hsend (IsPPTOn.cond htest hstart hrecv)).congr
  intro x
  simp only [warmDeliverWord,state,decide_eq_true_eq]

end QromOT.BatchOT.Global.CertifiedFixedCodec
