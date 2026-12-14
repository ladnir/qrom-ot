import QromOT.Efficiency.Sampling.CacheKit

/-! # Sampling a bounded private prefix with an initially empty history -/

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

/-- A sampler for a fixed-width classical prefix. Its statistical cost is paid
once per test execution, regardless of the number of activations. -/
structure PrefixSampler (orig : ∀ k, ProbComp (X k)) where
  sample : ∀ k, ProbComp (X k)
  ppt : IsPPTOn encUnary encBits (fun k => word (c k) <$> sample k)
  err : ℕ → NNReal
  negl : Negligible err
  close : ∀ k, CloseTo (orig k).eval (sample k).eval (err k)

def drawEmpty (u : ∀ k, ProbComp (X k)) (k : ℕ) (x : Header (F k)) :
    ProbComp (G k x).State :=
  (fun y => (split k x).symm (y,[])) <$> u k

variable {orig : ∀ k, ProbComp (X k)}

theorem drawEmpty_ppt (s : PrefixSampler c orig) :
    DrawPPT port G (drawEmpty G split s.sample) (fun k x => cacheState (split k x) (c k) (d k)) := by
  have h := s.ppt.preprocess (fst encUnary encBits)
  have h' := h.map (f := fun w => Encoding.delimit w ++ []) (output := encBits) (by fun_prop)
  simpa only [DrawPPT,drawEmpty,Functor.map_map,Function.comp_def,cacheState,
    Function.Embedding.trans_apply,Equiv.coe_toEmbedding,Equiv.apply_symm_apply,
    encProd_apply] using! h'

theorem drawEmpty_close (s : PrefixSampler c orig)
    (h : ∀ k x, (G k x).init = drawEmpty G split orig k x) (k : ℕ) (x : Header (F k)) :
    CloseTo (G k x).init.eval (drawEmpty G split s.sample k x).eval (s.err k) := by
  rw [h]
  simp only [drawEmpty, ProbComp.eval_map]
  exact (s.close k).map _

end QromOT.BatchOT.Global.CertifiedFixed
