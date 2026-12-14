import QromOT.Efficiency.Sampling.Reader

/-! Width-dependent normalization of raw bit lists. -/

namespace QromOT.BatchOT.Global.RegevGates

open Cslib Turing.MultiTapeTM ComputableInPolyTime

theorem normalize_ppt {X : Type} {enc : X ↪ List Bool} {n : X → ℕ} {w : X → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => List.ofFn (BitString.ofList (n x) (w x))) enc encBits :=
  (bitsTakeWithInput (bitsAppend hw ((bitsReplicate false).comp hn)) hn).of_enc_eq
    fun x => congrArg encBits (CertifiedProfile.paddedList (n x) (w x)).symm

end QromOT.BatchOT.Global.RegevGates
