import QromOT.Efficiency.Sampling.Frame
import QromOT.Efficiency.Sampling.Growth
import QromOT.Efficiency.Setup.Parsing

/-! # Transferring the row charge to encoded state growth -/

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

def cacheGrowth (a b : ℕ → ℕ) (p : PPTParam 0) (w : List Bool) :=
  w.length * (2 * (a p.secParam + b p.secParam) + 1)

theorem cacheGrowth_poly {a b : ℕ → ℕ}
    (ha : ComputableInPolyTime a encUnary encUnary)
    (hb : ComputableInPolyTime b encUnary encUnary) :
    PolyBounded (fun pair : PPTParam 0 × List Bool =>
      (encProd (encPPTParam 0) encBits pair).length) (fun pair => cacheGrowth a b pair.1 pair.2) := by
  have h : ComputableInPolyTime (fun x : PPTParam 0 × List Bool => cacheGrowth a b x.1 x.2)
      (encProd (encPPTParam 0) encBits) encUnary := by
    unfold cacheGrowth
    fun_prop
  exact h.polyBounded

variable {X : ℕ → Type} {a b : ℕ → ℕ}
  (split : ∀ k x, (G k x).State ≃ X k × List (BitString (a k) × BitString (b k)))
  (c : ∀ k, BitCode (X k)) (d : ∀ k, X k)

theorem stable_of_cache (price : ∀ k, J k → ℕ)
    (charge : ∀ k r w, price k (iR.decodeQuery k r w) ≤ w.length)
    (step : ∀ k x q s, ∀ r ∈ OracleComp.support (((G k x).handle q).run s),
      (split k x r.2).2.length ≤ (split k x s).2.length + price k q) :
    Stable iR lendR G (fun k x => cacheState (split k x) (c k) (d k)) own (cacheGrowth a b) := by
  intro p r x m out ho
  unfold bodyStep at ho
  obtain ⟨y,hy,rfl⟩ := OracleComp.mem_supportWith_map_iff.mp ho
  have hs := step p.secParam x _ m y (support_qLowerWith_subset _ _ _ _ _ hy)
  have hl := hs.trans (Nat.add_le_add_left (charge p.secParam r.1 r.2) _)
  dsimp only
  rw [cacheState_length,cacheState_length]
  have h := Nat.mul_le_mul_right (2 * (a p.secParam + b p.secParam) + 1) hl
  rw [Nat.add_mul] at h
  unfold cacheGrowth
  omega

theorem realJoint_charge {Sid : Type} [Session Sid] (F : ℕ → Params)
    (D : ∀ k, CertifiedNetworkCodecs.Fields (F k)) (sid : Sid) (k : ℕ)
    (r : (realJoint F D sid).Channel) (w : List Bool) :
    direct (writeCost (P := F k)) ((realJoint F D sid).decodeQuery k r w) ≤ w.length := by
  rcases r with r | r
  · exact Nat.zero_le _
  · exact CertifiedSetupWords.writeCount_decode_le_length (P := F k) sid r w

end QromOT.BatchOT.Global.CertifiedFixed
