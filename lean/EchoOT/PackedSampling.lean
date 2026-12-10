module

public import EchoOT.PackedInstance
public import CslibFrontier.Crypto.Game.CloseTo.UniformNat
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Computability.Interactive.Security.Repeat
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import all EchoOT.PackedInstance

/-!
# Bounded fair-bit sampling of the single-OT receiver's field coordinates

The public modulus is binary encoded. Each field coordinate uses its bit length plus
a precision parameter in fair bits. The same encoded polynomial-time program serves
the secret and the opposite address at every length.
-/
public section
namespace EchoOT.PackedSampling
open Cslib Cslib.Probability Cslib.ProbComp Turing.MultiTapeTM
open scoped ENNReal
open PackedInstance

abbrev Args := ℕ × ℕ × ℕ

@[expose] def argsEncoding := encPair encUnary (encPair encUnary encNat)

@[expose] noncomputable def residueList (a : Args) : ProbComp (List ℕ) :=
  OracleComp.replicate a.1 (sampleModNat (a.2.2.size + a.2.1) a.2.2)

/-- The encoded output contains residues in coordinate order. -/
theorem residueList_ppt : IsPPTOn argsEncoding (encList encNat) residueList := by
  unfold residueList argsEncoding
  apply IsPPTOn.replicate
  · apply isPPTOn_sampleModNat <;> fun_prop
  · fun_prop

noncomputable def fieldVector (q length precision : ℕ) :
    ProbComp (Fin length → ZMod q) :=
  independently ((Nat.cast : ℕ → ZMod q) <$> sampleModNat (q.size + precision) q) length

theorem fieldVector_close (q length precision : ℕ) [NeZero q] :
    CloseTo (PMF.uniformOfFintype (Fin length → ZMod q))
      (fieldVector q length precision).eval ((length : ℝ≥0∞) / 2 ^ precision) := by
  rw [fieldVector, independently_law]
  have h := (closeTo_uniform_sampleModNat (q.size + precision) q).iid length
  simp only [PMF.iid_eq_pi, PMF.pi_uniformOfFintype, ProbComp.eval_map] at *
  apply h.mono
  have hq : (q : ℝ≥0∞) ≤ 2 ^ q.size := by exact_mod_cast (Nat.lt_size_self q).le
  calc
    _ = (length : ℝ≥0∞) * q / 2 ^ (q.size + precision) := by rw [mul_div_assoc]
    _ ≤ length * (2 ^ q.size) / 2 ^ (q.size + precision) := by gcongr
    _ = _ := by
      rw [pow_add, mul_comm (2 ^ q.size), ENNReal.mul_div_mul_right] <;> first | positivity | finiteness

theorem residueList_law (q length precision : ℕ) [NeZero q] :
    (residueList (length, precision, q)).eval =
      (fieldVector q length precision).eval.map (fun x => List.ofFn fun i => (x i).val) := by
  have hc : (sampleModNat (q.size + precision) q).eval =
      (((Nat.cast : ℕ → ZMod q) <$> sampleModNat (q.size + precision) q).eval).map ZMod.val := by
    rw [eval_map, eval_sampleModNat, PMF.map_comp, PMF.map_comp]
    congr 1 with i : 1
    simp only [Function.comp_apply, ZMod.val_natCast, Nat.mod_mod]
  simpa only [residueList, fieldVector, eval_replicateFin, independently_law] using
    (eval_replicateFin_map hc length)

variable (p : Parameters) {Q V Proof PC SC : ℕ → Type}
  [∀ i, DecidableEq (Q i)] (B : Backend p Q V Proof PC SC)
attribute [local instance] Parameters.prime

noncomputable def receiver (i precision : ℕ) (A : p.Matrix i) :
    ProbComp (Real.ReceiverTape (primitives p B i A)) := do
  let secret ← fieldVector (p.q i) (p.dim i) precision
  let errors ← independently (B.noise i) (p.rows i)
  let opposite ← fieldVector (p.q i) (p.rows i) precision
  return ⟨secret, errors, opposite⟩

/-- Replacing both uniform field draws in the actual packed tape incurs a single
additive error. The error vector keeps the declared signed-error law. -/
theorem receiver_close (i precision : ℕ) (A : p.Matrix i) :
    CloseTo (receiverTape p B i A).eval (receiver p B i precision A).eval
      (((p.dim i : ℝ≥0∞) + p.rows i) / 2 ^ precision) := by
  simp only [receiverTape, receiver, eval_bind, eval_uniform, eval_pure, ENNReal.add_div]
  apply (fieldVector_close (p.q i) (p.dim i) precision).bind
  intro s _
  apply CloseTo.bind_right
  intro e _
  exact (fieldVector_close (p.q i) (p.rows i) precision).bind_left _

end EchoOT.PackedSampling
