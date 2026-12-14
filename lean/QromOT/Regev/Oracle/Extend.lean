import QromOT.Efficiency.Sampling.WriteField
import QromOT.Regev.Sizes

/-! # Zero extension of a field to the native oracle answer width -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.RegevGates

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOT QromOT.BatchOTq FS.Growing CertifiedNetworkPorts CertifiedPartyUniform

def extendCode {X : ℕ → Type} (A : ∀ k, BitCode (X k)) (w : ℕ → ℕ)
    (ha : HasWidth A) (hw : ComputableInPolyTime w encUnary encUnary)
    (le : ∀ k, (A k).width ≤ w k) :
    CertifiedRows.FieldCode A (fun k x => List.ofFn (bitVecEquiv (w k) (extend (A k) (w k) x))) where
  run p := p.2 ++ List.replicate (w p.1 - (A p.1).width) false
  ppt := bitsAppend (snd encUnary encBits)
    ((bitsReplicate false).comp ((unary_sub' hw ha).comp (fst encUnary encBits)))
  exact k x := by
    rw [extend, Equiv.apply_symm_apply]
    exact (ofFn_padBits (le k) ((A k).enc x)).symm

end QromOT.BatchOT.Global.RegevGates
