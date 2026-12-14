import QromOT.Efficiency.Sampling.Stable
import QromOT.Efficiency.Setup.Uniform

/-! # Uniform controllers for the two tests with ordered write caches -/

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
    (own : ∀ k, WirePos (O k))

open AuthenticatedLayout CertifiedNetworkBounds
open AuthReceiverReplayCaller (writeCost)
open AuthenticatedAbsorb (direct)

open CertifiedPartyUniform CertifiedNetworkPorts

variable {X : ℕ → Type} {a b : ℕ → ℕ}
  (split : ∀ k x, (G k x).State ≃ X k × List (BitString (a k) × BitString (b k)))
  (c : ∀ k, BitCode (X k)) (d : ∀ k, X k)

def cacheController
    (err : ℕ → NNReal) (he : Negligible err)
    (hi : ∀ k x, CloseTo (G k x).init.eval (draw k x).eval (err k))
    (hn : port.UniformNormalization)
    (hd : DrawPPT port G draw (fun k x => cacheState (split k x) (c k) (d k)))
    (hh : BodyPPT port iR lendR G (fun k x => cacheState (split k x) (c k) (d k)) own)
    (ha : ComputableInPolyTime a encUnary encUnary)
    (hb : ComputableInPolyTime b encUnary encUnary)
    (hc : HasValidation c)
    (hdef : ComputableInPolyTime (fun k => word (c k) (d k)) encUnary encBits)
    (hl : DepLift.HasLendCard 0 iR cardR)
    (price : ∀ k, J k → ℕ)
    (charge : ∀ k r w, price k (iR.decodeQuery k r w) ≤ w.length)
    (step : ∀ k x q s, ∀ r ∈ OracleComp.support (((G k x).handle q).run s),
      (split k x r.2).2.length ≤ (split k x s).2.length + price k q)
    (hel : ∀ k x q m, OracleComp.QueriesSatisfy IsElementaryReq (((G k x).handle q).run m)) :
    Controller port iR lendR G := by
  refine controllerOfBody port iR lendR G draw _ own err he hi hn hd hh ?_ hl
    (cacheGrowth a b) (cacheGrowth_poly ha hb)
    (stable_of_cache iR lendR G own split c d price charge step) hel
  have h := cacheState_normalize (fun k => split k (parseHeader port k [])) c d ha hb hc hdef
  simpa only [cacheState,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
    Equiv.apply_symm_apply] using! h

theorem realJoint_lend {Sid : Type} [Session Sid] (F : ℕ → Params)
    (D : ∀ k, CertifiedNetworkCodecs.Fields (F k)) (sid : Sid)
    (h : ComputableInPolyTime (fun k =>
      GlobalLayout.addressBits (F k) Sid + GlobalLayout.answerBits (F k)) encUnary encUnary) :
    DepLift.HasLendCard 0 (realJoint F D sid) (realPresentation F D sid).card := by
  let Ch := (realJoint F D sid).Channel
  let X := PPTParam 0 × (Ch × List Bool)
  let enc := encProd (encPPTParam 0) (encProd (encFinite Ch) encBits)
  refine ComputableInPolyTime.finite_cases (input := enc) (tagEncoding := encFinite _)
    (tag := fun x : X => x.2.1)
    (branch := fun ch x => (realPresentation F D sid).card x.1.secParam
      ((realJoint F D sid).decodeQuery x.1.secParam ch x.2.2)) (by unfold enc; fun_prop) ?_
  rintro (ch | ch)
  · apply (ComputableInPolyTime.const 0).of_enc_eq
    intro x
    congr 1
    change Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) ((CertifiedNetworkPorts.realPort F D).card _))
      (((CertifiedNetworkPorts.partyWords F D).sum (realRoutedWords F D)).decodeQuery x.1.secParam ch x.2.2) = 0
    rcases ((CertifiedNetworkPorts.partyWords F D).sum (realRoutedWords F D)).decodeQuery
      x.1.secParam ch x.2.2 with q | (q | q) <;> rfl
  · exact (CertifiedSetupWords.hasLendCard (n := 0) F sid h).comp
      (g := fun x : X => (x.1,ch,x.2.2)) (by unfold enc; fun_prop)

end QromOT.BatchOT.Global.CertifiedFixed
