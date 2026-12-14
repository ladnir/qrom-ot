module

public import EchoOT.HonestSimulationDecisionSeedTrace
public import EchoOT.HonestSimulationDecisionCodec
import all EchoOT.HonestSimulationDecisionPackedTrace

/-!
# Local compilation of the packed branch transitions

Amplitude contracts are stated at the sampler output, each trusted or
controller slot, and the cache handoff. The final acceptance probability
follows from those local contracts and orthogonality of the physical copies.
-/

public section

namespace EchoOT.HonestSimulation.Decision

open LocalUC NativeReplay NativeReplayScheduler NativeReplaySharedActivation
open NativeReplaySignature NativeReplayActors NativeReplayTimeline NativeReplayFlatten
open scoped BigOperators Classical

variable {O : Oracle} {n W : ℕ} {R Y : Type} [Fintype R] [Fintype Y]
variable (I : Instance O) (pub : I.Public n)
variable (k a : I.K n) (tape : Real.SenderTape (I.primitives n pub))
variable (default : (I.primitives n pub).Message)
variable (fits : O.addressWidth n + O.answerWidth n ≤ W) (Z Adv : Controller O)
variable (room : Room Z Adv n W)
variable (scratch : O.Address n) (decode : ∀ a : O.Address n, BitVec (O.answerWidth n) → O.Value n a)
variable (H : O.Table n) (v : World Z Adv (R := R) n)
variable (idleRead : Token O n (O.answerWidth n)) (idleActor : Bits W)
variable (capRead capActor : ℕ)
variable (emitRead : ℕ → Y → Token O n (O.answerWidth n)) (emitActor : ℕ → Y → Bits W)
variable (step : ℕ → Deferred.Space Y →ₗᵢ[ℂ] Deferred.Space Y)

local notation "T" => sessionTable O n H
local notation "pre" => prelude (R := R) I pub k a tape fits scratch decode
local notation "u" => attachToken (scratch,BitVec.ofNat (O.answerWidth n) 0)
  (environmentMemory fits Z Adv room.zMemory room.aMemory v)
local notation "post" => runCached (R := R) I pub k a tape default fits Z Adv room
local notation "lookup" => historyCache (R := R) I pub k a tape fits scratch decode idleRead capRead
local notation "lookupResidual" => afterReads I pub k a tape fits Z Adv room scratch decode H v idleRead capRead

/-- The physical cache drives the same logical suffix on each actual prelude
history. Contracts are local maps and the handoff's retained full state. -/
structure TapeMatch where
  initial : Deferred.Space Y
  first : ScriptLifting T idleRead pre emitRead step capRead
  prepared : initial = first.lift 0 () u
  later : ∀ (h : ReadHistory (O := O) (n := n) capRead)
      (cache : Cache (I.primitives n pub)), lookup h = some cache →
    ScriptLifting T idleActor (post cache) emitActor (Deferred.Later step capRead) capActor
  handoff : ∀ h cache (found : lookup h = some cache),
    first.lift capRead h
        (NativeReplayFlatten.residual (Script.control idleRead) pre T u h) =
      (later h cache found).lift 0 () (lookupResidual h)

theorem TapeMatch.branch_norm (M : TapeMatch I pub k a tape default fits Z Adv room scratch decode H v
    idleRead idleActor capRead capActor emitRead emitActor step)
    (h : ReadHistory (O := O) (n := n) capRead) (s : ActorHistory (W := W) capActor)
    (live : terminalAccept (R := R) I pub k a tape default fits Z Adv room scratch decode
      idleRead idleActor capRead capActor h s = true) :
    ‖Deferred.inBranch step emitRead capRead emitActor capActor M.initial (h,s)‖ =
      ‖terminalResidual I pub k a tape default fits Z Adv room scratch decode H v
        idleRead idleActor capRead capActor h s‖ := by
  cases found : lookup h with
  | none => simp [terminalAccept, found] at live
  | some cache =>
    unfold Deferred.inBranch
    rw [M.prepared,
      ScriptLifting.branch_matches T idleRead pre emitRead step M.first u capRead le_rfl h,
      M.handoff h cache found]
    rw [ScriptLifting.branch_matches T idleActor (post cache) emitActor (Deferred.Later step capRead)
      (M.later h cache found) (lookupResidual h) capActor le_rfl s, LinearIsometry.norm_map]
    simp [terminalResidual, found]

theorem TapeMatch.score (M : TapeMatch I pub k a tape default fits Z Adv room scratch decode H v
    idleRead idleActor capRead capActor emitRead emitActor step)
    (preBound : (pre).within capRead) (postBound : ∀ cache, (post cache).within capActor) :
    (∑ h : ReadHistory (O := O) (n := n) capRead × ActorHistory (W := W) capActor,
      if terminalAccept (R := R) I pub k a tape default fits Z Adv room scratch decode
          idleRead idleActor capRead capActor h.1 h.2 then
        ‖Deferred.inBranch step emitRead capRead emitActor capActor M.initial h‖ ^ 2 else 0) =
      glueScore I pub k a tape default fits Z Adv room scratch decode H v := by
  classical
  rw [glueScore_histories I pub k a tape default fits Z Adv room scratch decode H v idleRead idleActor
    capRead capActor preBound postBound, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro s _
  split
  · rw [TapeMatch.branch_norm I pub k a tape default fits Z Adv room scratch decode H v
      idleRead idleActor capRead capActor emitRead emitActor step M h s (by assumption)]
  · rfl

end EchoOT.HonestSimulation.Decision
