import EchoOT.BatchOT.Global.M6DeckReader

/-! Width-dependent normalization of raw bit lists. -/

namespace EchoOT.BatchOT.Global.M7Gates

open Cslib Turing.MultiTapeTM ComputableInPolyTime

theorem normalize_ppt {X : Type} {enc : X ↪ List Bool} {n : X → ℕ} {w : X → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x => List.ofFn (BitString.ofList (n x) (w x))) enc encBits :=
  (bitsTakeWithInput (bitsAppend hw ((bitsReplicate false).comp hn)) hn).of_enc_eq
    fun x => congrArg encBits (M6Profile.paddedList (n x) (w x)).symm

end EchoOT.BatchOT.Global.M7Gates
