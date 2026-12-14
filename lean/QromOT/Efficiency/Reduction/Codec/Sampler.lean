import QromOT.Efficiency.Reduction.Codec.Uniform
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Computability.Probabilistic.UniformNat

/-! # Bounded word samplers for private state fields -/

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM CertifiedNetworkPorts CertifiedPartyUniform
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false

/-- Exactly one fair draw per bit when all words are valid. -/
noncomputable def sampleFull {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) :
    ProbComp X :=
  (fun w => (Equiv.ofBijective c.enc ⟨c.enc.injective,h⟩).symm (CertifiedSetupWords.getWord _ w)) <$>
    BitString.sampleList c.width

theorem eval_sampleFull {X : Type} [Fintype X] [Nonempty X]
    (c : BitCode X) (h : Function.Surjective c.enc) :
    (sampleFull c h).eval = Cslib.Probability.PMF.uniformOfFintype X := by
  let e := Equiv.ofBijective c.enc ⟨c.enc.injective,h⟩
  rw [sampleFull, ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList, PMF.map_comp]
  have hh : (fun w => e.symm (CertifiedSetupWords.getWord c.width w)) ∘ List.ofFn = e.symm := by
    funext w
    change e.symm (CertifiedSetupWords.getWord c.width (List.ofFn w)) = e.symm w
    apply congrArg e.symm
    funext i
    simp [CertifiedSetupWords.getWord,i.isLt]
  rw [hh, Cslib.Probability.PMF.uniformOfFintype_map_equiv]

theorem encoded_sampleFull {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) :
    (word c <$> sampleFull c h).eval = (BitString.sampleList c.width).eval := by
  rw [sampleFull, ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp, BitString.eval_sampleList]
  refine (Cslib.Probability.PMF.map_congr_on_support _ _ id fun w hw => ?_).trans (PMF.map_id _)
  have hlen := BitString.mem_support_uniformList_iff.mp hw
  let e := Equiv.ofBijective c.enc ⟨c.enc.injective,h⟩
  change List.ofFn (e (e.symm (CertifiedSetupWords.getWord _ w))) = w
  rw [e.apply_symm_apply, ofFn_getWord hlen]

theorem sampleFull_ppt {X : ℕ → Type} {c : ∀ k, BitCode (X k)} (w : HasWidth c)
    (h : ∀ k, Function.Surjective (c k).enc) :
    IsPPTOn encUnary encBits (fun k => word (c k) <$> sampleFull (c k) (h k)) :=
  (isPPTOn_sampleList.preprocess w).congr (fun k => (encoded_sampleFull (c k) (h k)).symm)
/-- A fixed precision adds `prec` fair bits to the modulus bit length. No
rejection loop or sampling from the enlarged state type is used. -/
noncomputable def sampleScalar {X : Type} {q : ℕ} (e : ZMod q ≃ X) (prec : ℕ) :
    ProbComp X :=
  (fun x : ℕ => e (x : ZMod q)) <$> ProbComp.sampleModNat (q.size + prec) q

theorem eval_sampleScalar_close {X : Type} [Fintype X] [Nonempty X] {q : ℕ} [NeZero q]
    (e : ZMod q ≃ X) (prec : ℕ) :
    CloseTo (Cslib.Probability.PMF.uniformOfFintype X) (sampleScalar e prec).eval
      ((1 : ℝ≥0∞) / 2 ^ prec) := by
  have h := (closeTo_uniform_sampleModNat_residue q prec).map e
  rw [Cslib.Probability.PMF.uniformOfFintype_map_equiv, PMF.map_comp] at h
  simpa only [sampleScalar, ProbComp.eval_map, Function.comp_def] using h

/-- The only representation-specific obligation for the bounded scalar draw
is to encode one residue in the fixed field codec. -/
theorem sampleScalar_ppt {X : ℕ → Type} {q prec : ℕ → ℕ}
    (c : ∀ k, BitCode (X k)) (e : ∀ k, ZMod (q k) ≃ X k)
    (hw : ComputableInPolyTime (fun k => (q k).size + prec k) encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (encodeResidue : ComputableInPolyTime (fun p : ℕ × ℕ => word (c p.1) (e p.1 (p.2 : ZMod (q p.1))))
      (encProd encUnary encNat) encBits) :
    IsPPTOn encUnary encBits (fun k => word (c k) <$> sampleScalar (e k) (prec k)) := by
  have h := (isPPTOn_sampleModNat hw hq).map_with (f := fun k x => word (c k) (e k (x : ZMod (q k)))) encodeResidue
  simpa only [sampleScalar, Functor.map_map, Function.comp_def] using h

end QromOT.BatchOT.Global.CertifiedFixedCodec
