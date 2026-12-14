import QromOT.Efficiency.Simulator.Receiver.PlanTag

/-! # Final receiver dispatch composes only the selected word branch -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact
open Turing.MultiTapeTM
open CertifiedNetworkPorts

variable {α Op : Type} [DecidableEq Op] [Finite Op] {i : α ↪ List Bool} {P : α → Params}
  (plan : (a : α) → ReceiverPlan (P a))
  (code : (a : α) → BitCode (ReceiverResult (P a)))

def dispatchSource
    (keys : (a : α) → (P a).Flight1 → Option (FS.Message (P a)) →
      FunctionOracleComp Op (ReceiverResult (P a)))
    (correction : (a : α) → (P a).Flight5 → Option (FS.Message (P a)) →
      FunctionOracleComp Op (ReceiverResult (P a))) (a : α) :
    FunctionOracleComp Op (ReceiverResult (P a)) :=
  match plan a with
  | .quiet r => pure r
  | .keys K inbox => keys a K inbox
  | .correction f5 inbox => correction a f5 inbox

/-- The classifier reads only the corruption branch's scheduling tags.
Quiet outputs are computed locally. Each active branch certifies its
own primitive calls and packing and is entered only on a matching plan. -/
def receiverDispatchStage
    {keys : (a : α) → (P a).Flight1 → Option (FS.Message (P a)) →
      FunctionOracleComp Op (ReceiverResult (P a))}
    {correction : (a : α) → (P a).Flight5 → Option (FS.Message (P a)) →
      FunctionOracleComp Op (ReceiverResult (P a))}
    (classify : ComputableInPolyTime (fun a => (plan a).tag) i (encFinite (Fin 3)))
    (quietWord : α → List Bool) (hq : ComputableInPolyTime quietWord i encBits)
    (keyWord correctionWord : α → FunctionOracleComp Op (List Bool))
    (hk : IsOraclePPTOn i encBits keyWord) (hc : IsOraclePPTOn i encBits correctionWord)
    (hqEq : ∀ a r, plan a = .quiet r → quietWord a = word (code a) r)
    (hkEq : ∀ a K box, plan a = .keys K box → keyWord a = word (code a) <$> keys a K box)
    (hcEq : ∀ a f5 box, plan a = .correction f5 box → correctionWord a = word (code a) <$> correction a f5 box) :
    WordStage i code (dispatchSource plan keys correction) := by
  let branch : Fin 3 → α → FunctionOracleComp Op (List Bool) := fun j =>
    if j = 0 then fun a => pure (quietWord a) else if j = 1 then keyWord else correctionWord
  have hb (j : Fin 3) : IsOraclePPTOn i encBits (branch j) := by
    fin_cases j
    · exact hq.isOraclePPTOn
    · exact hk
    · exact hc
  exact {
    run a := branch (plan a).tag a
    ppt := IsOraclePPTOn.finite_cases classify hb
    exact a := by
      cases h : plan a with
      | quiet r => simpa [branch,ReceiverPlan.tag,dispatchSource,h] using congrArg (pure (f := FunctionOracleComp Op)) (hqEq a r h)
      | keys K box => simpa [branch,ReceiverPlan.tag,dispatchSource,h] using hkEq a K box h
      | correction f5 box => simpa [branch,ReceiverPlan.tag,dispatchSource,h] using hcEq a f5 box h }

end QromOT.BatchOT.Global.SimQPT
