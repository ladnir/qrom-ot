import QromOT.Efficiency.Sampling.DrawEmpty

/-! # Reduction to fixed-prefix sampling and the lowered transition -/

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
    (own : ∀ k, WirePos (O k))

open AuthenticatedLayout CertifiedNetworkBounds
open AuthReceiverReplayCaller (writeCost)
open AuthenticatedAbsorb (direct)

open CertifiedPartyUniform CertifiedNetworkPorts

variable {X : ℕ → Type} {a b : ℕ → ℕ}
  (split : ∀ k x, (G k x).State ≃ X k × List (BitString (a k) × BitString (b k)))
  (c : ∀ k, BitCode (X k)) (d : ∀ k, X k)

def sampledController {orig : ∀ k, ProbComp (X k)} (s : PrefixSampler c orig)
    (empty : ∀ k x, (G k x).init = drawEmpty G split orig k x)
    (hn : port.UniformNormalization)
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
    Controller port iR lendR G :=
  cacheController port iR lendR G (drawEmpty G split s.sample) own split c d
    s.err s.negl (drawEmpty_close G split c s empty) hn (drawEmpty_ppt port G split c d s)
    hh ha hb hc hdef hl price charge step hel

end QromOT.BatchOT.Global.CertifiedFixed
