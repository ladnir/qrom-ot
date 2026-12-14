import EchoOT.BatchOT.Global.M6DeckWriteField
import EchoOT.Compressed.AsymSizes38

/-! # Zero extension of a field to the native oracle answer width -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M7Gates

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open EchoOT.BatchOT EchoOT.BatchOTq FS.Growing38 M6NetworkPorts M6PartyUniform

def extendCode {X : ℕ → Type} (A : ∀ k, BitCode (X k)) (w : ℕ → ℕ)
    (ha : HasWidth A) (hw : ComputableInPolyTime w encUnary encUnary)
    (le : ∀ k, (A k).width ≤ w k) :
    M6Rows.FieldCode A (fun k x => List.ofFn (bitVecEquiv (w k) (extend (A k) (w k) x))) where
  run p := p.2 ++ List.replicate (w p.1 - (A p.1).width) false
  ppt := bitsAppend (snd encUnary encBits)
    ((bitsReplicate false).comp ((unary_sub' hw ha).comp (fst encUnary encBits)))
  exact k x := by
    rw [extend, Equiv.apply_symm_apply]
    exact (ofFn_padBits (le k) ((A k).enc x)).symm

end EchoOT.BatchOT.Global.M7Gates
