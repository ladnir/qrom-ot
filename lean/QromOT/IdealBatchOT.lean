import QromOT.Protocol.Interactive.Ideal
import CslibFrontier.Crypto.Protocols.UC.Functionality.MethodSyntax
import Mathlib.Tactic.FinCases

/-! # Ideal batch oblivious transfer

At each position the sender offers two messages and the receiver chooses one.
Either input may arrive first. Only the first input from each party counts.
The adversary learns the readiness and delivery flags and controls release of
the whole batch. Programming the global oracle is a separate operation of the
wrapper in `QromOT.Theorem`.
-/

namespace QromOT.BatchOTq

open QromOT.BatchOT Cslib Cslib.Crypto.Protocols.UC
open scoped Cslib.Crypto.Protocols.UC.MethodSyntax

functionality IdealBatchOT (P : Params) where
  parties [Sender, Receiver]
  state BatchState P
  party (BatchInput P) → Option (OTOutput P.Output)
  backdoor OTBackdoor → OTBackdoorReply
  initial := fun _ _ => pure {}
  | offer (M : P.Pairs) as .send from Sender : Unit := do
    let s ← get
    if s.senderMsgs.isNone then set { s with senderMsgs := some M }
  | choose (σ : P.Choice) from Receiver : Unit := do
    let s ← get
    if s.receiverChoice.isNone then set { s with receiverChoice := some σ }
  | poll as .query from Receiver : Option (OTOutput P.Output) := do
    let s ← get
    if s.aborted then return some .aborted
    if s.delivered then
      if let some M := s.senderMsgs then
        if let some σ := s.receiverChoice then
          return some (.delivered (fun j => M j (σ j)))
    return none
  | status as .query from adversary : OTBackdoorReply := do
    return .status (← get).status
  | deliver from adversary : OTBackdoorReply := do
    let s ← get
    if s.senderMsgs.isSome && s.receiverChoice.isSome && !s.aborted then
      set { s with delivered := true }
    return .ack
  | abort from adversary : OTBackdoorReply := do
    let s ← get
    if !s.delivered then set { s with aborted := true }
    return .ack

/-- The six methods give the transitions used throughout the security proof,
including repeated requests and requests from the wrong party. -/
theorem IdealBatchOT.ideal_eq_fbatchOT (P : Params) : IdealBatchOT.ideal P = fbatchOT P := by
  unfold IdealBatchOT.ideal fbatchOT
  congr 1
  · funext caller request state
    rcases state with ⟨M, σ, delivered, aborted⟩
    fin_cases caller <;> cases request <;> try rfl
    · cases M <;> rfl
    · cases σ <;> rfl
    · cases aborted <;> cases delivered <;> cases M <;> cases σ <;> rfl
  · funext request state
    rcases state with ⟨M, σ, delivered, aborted⟩
    cases request with
    | query => rfl
    | deliver => cases M <;> cases σ <;> cases aborted <;> rfl
    | abort => cases delivered <;> rfl

end QromOT.BatchOTq
