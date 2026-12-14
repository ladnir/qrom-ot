import QromOT.Efficiency.Sampling.PassiveDispatch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma

/-! # Continuing from a private draw at a variable security parameter

Keep the input next to its sampled value. The dependent pair encoding is
the concatenation already produced by the strict input-retention machine.
No decoding oracle or additional sampling step is needed.
-/

namespace QromOT.BatchOT.Global.CertifiedFixed

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
variable {X Z : Type} {Y : X → Type} {enc : X ↪ List Bool}
    {code : ∀ x, Y x ↪ List Bool} {out : Z ↪ List Bool} {draw : ∀ x, ProbComp (Y x)}

theorem retainDraw
    (h : IsPPTOn enc encBits (fun x => code x <$> draw x)) :
    IsPPTOn enc (encSigma enc code) (fun x => Sigma.mk x <$> draw x) := by
  apply isPPTOn_iff_encoded.mpr
  refine (isPPTOn_iff_encoded.mp h.keep_input).congr ?_
  intro x
  simp only [ProbComp.eval_map,PMF.map_comp]
  rfl

theorem mapDraw (f : (Σ x, Y x) → Z)
    (h : IsPPTOn enc encBits (fun x => code x <$> draw x))
    (hf : ComputableInPolyTime f (encSigma enc code) out) :
    IsPPTOn enc out (fun x => (fun y => f ⟨x,y⟩) <$> draw x) := by
  simpa only [Functor.map_map,Function.comp_def] using (retainDraw h).map hf

theorem bindDraw (f : (Σ x, Y x) → ProbComp Z)
    (h : IsPPTOn enc encBits (fun x => code x <$> draw x))
    (hf : IsPPTOn (encSigma enc code) out f) :
    IsPPTOn enc out (fun x => draw x >>= fun y => f ⟨x,y⟩) := by
  simpa only [bind_map_left] using (retainDraw h).bind hf

theorem readDraw (enc : X ↪ List Bool) (code : ∀ x, Y x ↪ List Bool) :
    ComputableInPolyTime (fun a : Σ x, Y x => code a.1 a.2) (encSigma enc code) encBits :=
  (snd enc encBits).comp (sigmaView enc encBits (fun x => code x) (fun _ _ => rfl))

end QromOT.BatchOT.Global.CertifiedFixed
