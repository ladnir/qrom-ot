import QromOT.Regev.Matrix

/-! # Exact distributions of the growing key challenge -/

noncomputable section
namespace QromOT.BatchOT.FS.Growing.Regev

open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Asym Asym.Narrow Asym.Narrow.BinaryWords Kernel
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_prod pi pi_apply pi_map pi_bind
  pi_uniformOfFintype uniformOfFintype_bind_map uniformOfFintype_map_equiv)
open scoped NNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096

def realRow (k : ℕ) : PMF (RowPair k) :=
  (uniformOfFintype (Bits (aSize k))).bind fun A =>
    (uniformOfFintype (Bits (kcSize k))).map fun c => (A, scheme.pub k A c)

def realLWE (k : ℕ) := LWE.publicMatrixLaw (n k) (samples k) (sampledNoise k)

theorem real_law (k : ℕ) : (realRow k).map (matrixPair k) = realLWE k := by
  let e : Bits (n k * width k) × Bits (samples k * GaussianSampler.tape k) ≃ Bits (kcSize k) :=
    Fin.appendEquiv _ _
  have hnoise : pi (fun _ : Fin (samples k) => sampledNoise k) =
      (uniformOfFintype (Bits (samples k * GaussianSampler.tape k))).map
        (fun w i => drawResidue k (splitTapes _ _ w i)) := by
    unfold sampledNoise
    rw [pi_map, pi_uniformOfFintype, ← uniformOfFintype_map_equiv
      (splitTapes (samples k) (GaussianSampler.tape k)), PMF.map_comp]
    rfl
  unfold realRow
  change _ = (uniformOfFintype (Fin (n k) → Rq k)).bind fun s =>
    (uniformOfFintype (Matrix (Fin (samples k)) (Fin (n k)) (Rq k))).bind fun B =>
      (pi (fun _ : Fin (samples k) => sampledNoise k)).bind fun w =>
        PMF.pure (LWE.publicMatrix B s w)
  rw [PMF.map_bind, ← uniformOfFintype_map_equiv (blocks (n k) _ (positive k)),
    ← uniformOfFintype_map_equiv (matrixPart k), hnoise, PMF.bind_map]
  simp only [Function.comp_def, PMF.bind_map]
  rw [PMF.bind_comm]
  congr 1
  funext A
  rw [← uniformOfFintype_map_equiv e, PMF.map_comp, PMF.map_comp,
    ← uniformOfFintype_prod, PMF.map_bind]
  congr 1
  funext v
  rw [PMF.map_comp, ← PMF.bind_pure_comp]
  congr 1
  funext w
  exact congrArg PMF.pure (public_eq k A v w)

local instance (k : ℕ) : Nonempty (params scheme k).RowPub := ⟨fun _ => 0⟩

open QromOT.BatchOT

end QromOT.BatchOT.FS.Growing.Regev
