import QromOT.Efficiency.Sampling.Cache
import QromOT.Efficiency.Sampling.Elementary

/-! # Reading an ordered replay history from the body suffix -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime CertifiedNetworkPorts CertifiedPartyUniform CertifiedPrefix
open Cslib.Encoding (undelimit dropDelimited undelimit_delimit_append dropDelimited_delimit_append)
set_option backward.isDefEq.respectTransparency false

variable {a b : ℕ → ℕ}

theorem cacheState_normalize {Y X : ℕ → Type}
    (split : ∀ k, Y k ≃ X k × List (BitString (a k) × BitString (b k)))
    (c : ∀ k, BitCode (X k)) (d : ∀ k, X k)
    (ha : ComputableInPolyTime a encUnary encUnary)
    (hb : ComputableInPolyTime b encUnary encUnary)
    (hc : HasValidation c)
    (hd : ComputableInPolyTime (fun k => word (c k) (d k)) encUnary encBits) :
    ComputableInPolyTime (fun y : SizedWord =>
      let cd := cacheState (split y.1) (c y.1) (d y.1)
      cd.enc (cd.decode (payload y.2))) encSizedWord encBits := by
  have hk := fst encUnary encBits
  have hw := payload_ppt.comp (snd encUnary encBits)
  have h₁ := (normalize_ppt c d hc hd).comp (hk.prod (ComputableInPolyTime.undelimit.comp hw))
  have h₂ := (cache_normalize ha hb).comp (hk.prod (ComputableInPolyTime.dropDelimited.comp hw))
  refine (h₁.prod h₂).of_enc_eq ?_
  intro y
  simp only [cacheState,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
    Equiv.apply_symm_apply,encProd_apply,encBits_apply,Function.comp_apply]

def frameWords (w : List Bool) : List Bool :=
  (frames w).flatMap (fun x => true :: x) ++ [false]

theorem frameWords_cache {a b : ℕ} (c : List (BitString a × BitString b)) :
    frameWords ((cacheCode a b).enc c) = CertifiedReplay.frame c := by
  simp only [frameWords,cacheCode,frames_encList,List.flatMap_map,CertifiedReplay.frame,
    entryCode,word_prod]
  rfl

theorem frameWords_ppt : ComputableInPolyTime frameWords encBits encBits := by
  have h := flatMapToBitsWithInput (f := fun _ x => true :: x) computableInPolyTime_frames
    (by fun_prop)
  unfold frameWords
  fun_prop

theorem frameFromState_ppt (ha : ComputableInPolyTime a encUnary encUnary)
    (hb : ComputableInPolyTime b encUnary encUnary) :
    ComputableInPolyTime (fun y : SizedWord =>
      CertifiedReplay.frame ((cacheCode (a y.1) (b y.1)).decode (dropDelimited (payload y.2))))
        encSizedWord encBits := by
  refine (frameWords_ppt.comp ((cache_normalize ha hb).comp
    ((fst encUnary encBits).prod (ComputableInPolyTime.dropDelimited.comp
      (payload_ppt.comp (snd encUnary encBits)))))).of_enc_eq ?_
  intro y
  exact congrArg encBits (frameWords_cache _).symm

end QromOT.BatchOT.Global.CertifiedFixed
