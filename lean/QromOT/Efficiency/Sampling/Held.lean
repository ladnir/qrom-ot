import QromOT.Efficiency.Sampling.Codec

/-! # Keeping the classical header through every activation -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Probability Cslib.Crypto Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open FullParallel Turing.MultiTapeTM ComputableInPolyTime CertifiedPrefix CertifiedHash
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {F : ℕ → Params} {O J : ℕ → Type} {L R : ∀ k, J k → Type}
    {cardR : ∀ k, J k → ℕ} (port : CertifiedSender.KeyReplyPort F)
    (iR : DepWordInterface R) (lendR : ∀ k i, L k i ≃ Fin (cardR k i))
    (G : ∀ k, Header (F k) → Closed (O k) (L k) (R k))
    (draw : ∀ k x, ProbComp (G k x).State)
    (codec : ∀ k x, WordCodec (G k x).State)
    (own : ∀ k, WirePos (O k))

def heldCodec : DepQStateCodec (held G draw (parseHeader port)) :=
  fun k _ => stateHeader port (codec k)

abbrev DrawPPT := IsPPTOn (encProd encUnary encBits) encBits
  (fun y : ℕ × List Bool =>
    let x := parseHeader port y.1 y.2
    (codec y.1 x).enc <$> draw y.1 x)

theorem init_header {X : Type} {e : X ↪ List Bool} {k : X → ℕ} {a : X → List Bool}
    (hn : port.UniformNormalization) (hd : DrawPPT port G draw codec)
    (hk : ComputableInPolyTime k e encUnary) (ha : ComputableInPolyTime a e encBits) :
    IsPPTOn e encBits (fun y => (heldCodec port G draw codec (k y) ∅).enc <$>
      load G draw (parseHeader port) (k y) (a y)) := by
  have h := IsPPTOn.map_with (f := fun y => joinHeader port (k y) (parseHeader port (k y) (a y)))
    (right := encBits) (hd.preprocess (hk.prod ha))
    (joinParsed_ppt port hn (hk.comp (fst _ _)) (ha.comp (fst _ _)) (snd _ _))
  simpa only [load,heldCodec,withHeader,Function.comp_apply,Functor.map_map] using! h

def bodyStep (p : PPTParam 0) (r : iR.Channel × List Bool) (x : Header (F p.secParam))
    (m : (G p.secParam x).State) :
    FunctionOracleComp (DeviceOperation ⊕ closedWords.Channel) (List Bool × List Bool) :=
  let k := p.secParam
  let q := iR.decodeQuery k r.1 r.2
  (fun y => (iR.reply k q y.1,(codec k x).enc y.2)) <$>
    qLowerWith (closedWords.atParam k) (emptyLend k)
      (WirePos.frame (own k) (cardR k q) (lendR k q)) p.replyBound
      (((G k x).handle q).run m)

def rawStep (p : PPTParam 0) (r : iR.Channel × List Bool) (w : List Bool) :=
  let x := parseHeader port p.secParam w
  bodyStep iR lendR G codec own p r x ((codec p.secParam x).decode (payload w))

theorem step_header (p : PPTParam 0) (r : iR.Channel × List Bool) (w : List Bool) :
    qWordHandleDep (held G draw (parseHeader port)) closedWords iR emptyLend lendR own
      (heldCodec port G draw codec) p r w =
    (fun y => (y.1,joinHeader port p.secParam (parseHeader port p.secParam w) y.2)) <$>
      rawStep port iR lendR G codec own p r w := by
  simp only [qWordHandleDep,qWordHandle,held,withHeader,heldCodec,stateHeader,StateT.run,
    rawStep,bodyStep,qLowerWith_map,Functor.map_map]
  rfl

abbrev BodyPPT := IsOraclePPTOn
    (encHandlerCall (encPPTParam 0) (encFinite iR.Channel) encBits)
    (encProd encBits encBits)
    (fun x => rawStep port iR lendR G codec own x.1 x.2.1 x.2.2)

theorem handle_header (hn : port.UniformNormalization) (hh : BodyPPT port iR lendR G codec own) :
    IsOraclePPTOn (encHandlerCall (encPPTParam 0) (encFinite iR.Channel) encBits)
      (encProd encBits encBits) (fun x => qWordHandleDep (held G draw (parseHeader port))
        closedWords iR emptyLend lendR own (heldCodec port G draw codec) x.1 x.2.1 x.2.2) := by
  simp_rw [step_header]
  refine IsOraclePPTOn.map_with hh ?_
  unfold encHandlerCall
  refine ComputableInPolyTime.prod ?_ ?_
  · fun_prop
  · exact joinParsed_ppt port hn (by fun_prop) (by fun_prop) (by fun_prop)

end QromOT.BatchOT.Global.CertifiedFixed
