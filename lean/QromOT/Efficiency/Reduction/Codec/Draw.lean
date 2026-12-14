import QromOT.Efficiency.Reduction.Codec.Sampler
import QromOT.Efficiency.Simulator.InitPPT
import QromOT.Efficiency.Simulator.PackedVector
import CslibFrontier.Probability.StatisticalDistance.Product

/-! # Assemble certified samplers using the actual state word layouts -/

namespace QromOT.BatchOT.Global.CertifiedFixedCodec
open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM CertifiedNetworkPorts CertifiedPartyUniform
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem word_prod {A B : Type} (a : BitCode A) (b : BitCode B) (x : A) (y : B) :
    word (a.prod b) (x,y) = word a x ++ word b y := by
  exact List.ofFn_fin_append _ _

/-- The machine draws a word in the fixed field encoding. The ideal law is
only needed to quantify the statistical change caused by the sampler. -/
structure EncodedSampler {X : ℕ → Type} (c : ∀ k, BitCode (X k)) (ideal : ∀ k, PMF (X k)) where
  draw : ∀ k, ProbComp (X k)
  error : ℕ → ℝ≥0∞
  close : ∀ k, CloseTo (ideal k) (draw k).eval (error k)
  ppt : IsPPTOn encUnary encBits (fun k => word (c k) <$> draw k)

namespace EncodedSampler

noncomputable def transfer {X Y : ℕ → Type} {c : ∀ k, BitCode (X k)} {μ : ∀ k, PMF (X k)}
    (h : EncodedSampler c μ) (e : ∀ k, Y k ≃ X k) :
    EncodedSampler (fun k => (c k).transfer (e k)) (fun k => (μ k).map (e k).symm) where
  draw k := (e k).symm <$> h.draw k
  error := h.error
  close k := by simpa only [ProbComp.eval_map] using (h.close k).map (e k).symm
  ppt := h.ppt.congr fun k => by
    rw [ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp]
    apply congrArg (fun f => (h.draw k).eval.map f)
    funext x
    change word (c k) x = word (c k) ((e k) ((e k).symm x))
    rw [Equiv.apply_symm_apply]

noncomputable def prod {X Y : ℕ → Type} {a : ∀ k, BitCode (X k)} {b : ∀ k, BitCode (Y k)}
    {μ : ∀ k, PMF (X k)} {ν : ∀ k, PMF (Y k)}
    (ha : EncodedSampler a μ) (hb : EncodedSampler b ν) :
    EncodedSampler (fun k => (a k).prod (b k)) (fun k => (μ k).bind fun x => (ν k).map (fun y => (x,y))) where
  draw k := do
    let x ← ha.draw k
    let y ← hb.draw k
    pure (x,y)
  error k := ha.error k + hb.error k
  close k := by
    simp only [ProbComp.eval_bind,ProbComp.eval_pure]
    refine ((ha.close k).bind_left _).trans ?_
    exact CloseTo.bind_right _ (fun x _ => (hb.close k).bind_left (fun y => PMF.pure (x,y)))
  ppt := (SimQPT.appendDraw_ppt ha.ppt hb.ppt).congr fun k => by
    simp only [SimQPT.appendDraw,ProbComp.eval_bind,ProbComp.eval_map,ProbComp.eval_pure,
      PMF.bind_map,PMF.map_bind,PMF.pure_map,Function.comp_def]
    simp only [word_prod]

/-- Vector draws use precisely the public row count and concatenate the
encoded words in their original order. Their errors add over rows. -/
noncomputable def replicate {X : ℕ → Type} [∀ k, Finite (X k)] {c : ∀ k, BitCode (X k)} {μ : ∀ k, PMF (X k)}
    (h : EncodedSampler c μ) {n : ℕ → ℕ} (hn : ComputableInPolyTime n encUnary encUnary) :
    EncodedSampler (fun k => (c k).pi (n k)) (fun k => PMF.iid (μ k) (n k)) where
  draw k := OracleComp.replicateFin (n k) (h.draw k)
  error k := n k * h.error k
  close k := by
    rw [ProbComp.eval_replicateFin]
    simpa only [PMF.iid_eq_pi] using (h.close k).iid (n k)
  ppt := by
    have hf : ComputableInPolyTime (fun w : List (List Bool) => w.flatten)
        (encList encBits) encBits := ComputableInPolyTime.bitsFlatten (by fun_prop)
    refine ((h.ppt.replicate hn).map hf).congr fun k => ?_
    rw [OracleComp.replicate_map, ← OracleComp.map_ofFn_replicateFin,
      Functor.map_map, Functor.map_map, ProbComp.eval_map, ProbComp.eval_map]
    apply congrArg (fun f => (ProbComp.eval (OracleComp.replicateFin (n k) (h.draw k))).map f)
    funext x
    simpa only [Function.comp_apply, List.map_ofFn, List.ofFn_eq_map, List.map_map, Function.comp_def] using
      (SimQPT.packed_vector (c k) x).symm

noncomputable def withLaw {X : ℕ → Type} {c : ∀ k, BitCode (X k)} {μ ν : ∀ k, PMF (X k)}
    (h : EncodedSampler c μ) (eq : ∀ k, μ k = ν k) : EncodedSampler c ν where
  draw := h.draw
  error := h.error
  close k := (eq k) ▸ h.close k
  ppt := h.ppt

end EncodedSampler
end QromOT.BatchOT.Global.CertifiedFixedCodec
