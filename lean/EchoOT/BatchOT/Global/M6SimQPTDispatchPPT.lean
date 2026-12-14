import EchoOT.BatchOT.Global.M6SimQPTReceiverWordResult

/-! # Uniform assembly of a branch returning a packed network reply and state -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

variable {X Op : Type} [DecidableEq Op] [Finite Op] {i : X ↪ List Bool}

theorem schedule_result_ppt {schedule : X → FunctionOracleComp Op (List Bool)}
    {width : X → ℕ} {flag : X → Bool} {party : X → List Bool × List Bool}
    (hs : IsOraclePPTOn i encBits schedule)
    (hw : ComputableInPolyTime width i encUnary)
    (hf : ComputableInPolyTime flag i encBool)
    (hp : ComputableInPolyTime party i (encProd encBits encBits)) :
    IsOraclePPTOn i (encProd encBits encBits)
      (fun x => if flag x then (receiverResultSplit (width x) <$> schedule x) else pure (party x)) := by
  exact IsOraclePPTOn.ite hf (hs.map_with (receiverResultSplit_ppt hw))
    (hp.isOraclePPTOn (Operation := Op))

end EchoOT.BatchOT.Global.M6SimQPT
