module

public import EchoOT.HonestSimulationDecisionTwoPhases
import all EchoOT.HonestSimulationDecisionTimeline

/-!
# The exact recorded histories of the honest staged test

The first alphabet records trusted joint-oracle replies. Its terminal result
is the private cache. The second alphabet records actual native actor words
with the same live table and retained observer state.
-/

public section

namespace EchoOT.HonestSimulation.Decision

open LocalUC NativeReplay NativeReplayScheduler NativeReplaySharedActivation
open NativeReplaySignature NativeReplayActors NativeReplayTimeline NativeReplayFlatten
open scoped BigOperators Classical

variable {O : Oracle} {n W : ℕ} {R : Type} [Fintype R]
variable (I : Instance O) (pub : I.Public n)
variable (k a : I.K n) (tape : Real.SenderTape (I.primitives n pub))
variable (default : (I.primitives n pub).Message)
variable (fits : O.addressWidth n + O.answerWidth n ≤ W) (Z Adv : Controller O)
variable (room : Room Z Adv n W)
variable (scratch : O.Address n) (decode : ∀ a : O.Address n, BitVec (O.answerWidth n) → O.Value n a)
variable (H : O.Table n) (v : World Z Adv (R := R) n)
variable (idleRead : Token O n (O.answerWidth n)) (idleActor : Bits W)
variable (capRead capActor : ℕ)

abbrev ReadHistory := History (Token O n (O.answerWidth n)) capRead
abbrev ActorHistory := History (Bits W) capActor

@[expose] noncomputable def historyCache (h : ReadHistory (O := O) (n := n) capRead) :
    Option (Cache (I.primitives n pub)) :=
  (state (Script.control idleRead) (prelude (R := R) I pub k a tape fits scratch decode) h).result

@[expose] noncomputable def afterReads (h : ReadHistory (O := O) (n := n) capRead) :
    NativeReplaySharedActivation.Space fits (Ref W R) :=
  let pre := prelude (R := R) I pub k a tape fits scratch decode
  let initial := attachToken (scratch,0#(O.answerWidth n))
    (environmentMemory fits Z Adv room.zMemory room.aMemory v)
  ClassicalPort.residual (scratch,0#(O.answerWidth n))
    (NativeReplayFlatten.residual (Script.control idleRead) pre (sessionTable O n H) initial h)

@[expose] noncomputable def terminalAccept
    (h : ReadHistory (O := O) (n := n) capRead) (s : ActorHistory (W := W) capActor) : Bool :=
  match historyCache (R := R) I pub k a tape fits scratch decode idleRead capRead h with
  | none => false
  | some cache =>
    let p := runCached (R := R) I pub k a tape default fits Z Adv room cache
    (((state (Script.control idleActor) p s).result).map Result.accepted).getD false

@[expose] noncomputable def terminalResidual
    (h : ReadHistory (O := O) (n := n) capRead) (s : ActorHistory (W := W) capActor) :
    NativeReplaySharedActivation.Space fits (Ref W R) :=
  match historyCache (R := R) I pub k a tape fits scratch decode idleRead capRead h with
  | none => 0
  | some cache =>
    let p := runCached (R := R) I pub k a tape default fits Z Adv room cache
    let u := afterReads I pub k a tape fits Z Adv room scratch decode H v idleRead capRead h
    NativeReplayFlatten.residual (Script.control idleActor) p (sessionTable O n H) u s

/-- This is the same staged evaluator used by the packed LWE reduction.
Every branch contributes the exact squared norm of the remaining live state. -/
theorem glueScore_histories
    (preBound : (prelude (R := R) I pub k a tape fits scratch decode).within capRead)
    (postBound : ∀ cache, (runCached (R := R) I pub k a tape default fits Z Adv room cache).within capActor) :
    glueScore I pub k a tape default fits Z Adv room scratch decode H v =
      ∑ h : ReadHistory (O := O) (n := n) capRead,
      ∑ s : ActorHistory (W := W) capActor,
        if terminalAccept (R := R) I pub k a tape default fits Z Adv room scratch decode idleRead idleActor
            capRead capActor h s then
          ‖terminalResidual I pub k a tape default fits Z Adv room scratch decode H v idleRead idleActor
            capRead capActor h s‖ ^ 2 else 0 := by
  let C := Cache (I.primitives n pub)
  let V := NativeReplaySharedActivation.Space fits (Ref W R)
  let test (result : Result (Replay (I.primitives n pub).Message)) (u : V) : ℝ :=
    if result.accepted then ‖u‖ ^ 2 else 0
  let continuation (cache : C) (u : Decision.Space O n (O.answerWidth n) (ActorRegisters (R := R) fits)) :=
    (runCached I pub k a tape default fits Z Adv room cache).evaluate (sessionTable O n H) test
      (ClassicalPort.residual (scratch,0#(O.answerWidth n)) u)
  have zero (cache : C) : continuation cache 0 = 0 := by
    unfold continuation
    rw [map_zero, script_zero]
    intro result
    simp [test]
  unfold glueScore
  rw [Script.schedule_evaluate idleRead _ _ capRead preBound continuation zero]
  apply Finset.sum_congr rfl
  intro h _
  have name : (state (Script.control idleRead) (prelude (R := R) I pub k a tape fits scratch decode) h).result =
      historyCache (R := R) I pub k a tape fits scratch decode idleRead capRead h := rfl
  rw [name]
  cases eq : historyCache (R := R) I pub k a tape fits scratch decode idleRead capRead h with
  | none => simp [terminalAccept, eq]
  | some cache =>
    simp only [Option.map_some, Option.getD_some]
    change (runCached I pub k a tape default fits Z Adv room cache).evaluate (sessionTable O n H) test
      (afterReads I pub k a tape fits Z Adv room scratch decode H v idleRead capRead h) = _
    rw [Script.schedule_evaluate idleActor _ _ capActor (postBound cache) test (by intro x; simp [test])]
    apply Finset.sum_congr rfl
    intro s _
    simp only [terminalAccept, terminalResidual, eq]
    cases (state (Script.control idleActor) (runCached (R := R) I pub k a tape default fits Z Adv room cache) s).result <;> rfl

end EchoOT.HonestSimulation.Decision
