import QromOT.Grouped.PadMix

/-! # Switching the entire packet to the cancellation tweak -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
open QromOT.BatchOTq.Receiver.Rows
open PadSwap (Shift swap realView fakeView)


variable (H : RowHiding P) (enc : ProbComp P.EncCoins)

def joint (f : (ZMod 2 → P.Offset) → Vector S H → ℝ) : ℝ :=
  𝔼 D, average (sample S H enc) (f D)

theorem joint_comm {X : Type} [Fintype X] [Nonempty X]
    (f : (ZMod 2 → P.Offset) → Vector S H → X → ℝ) :
    joint H enc (fun D w => 𝔼 x, f D w x) = 𝔼 x, joint H enc (fun D w => f D w x) := by
  unfold joint
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun D _ => ?_
  simp only [← average_uniform,average_comm (sample S H enc) (𝒰 X) (f D)]

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)

variable (s : S.Sender) (h : BitVec P.wb) [Disclosure S.codec]

def bodyMean (split hide : Bool) :=
  𝔼 r, 𝔼 z, 𝔼 T, tailScore sid E Y ρ g H T (withSeeds {s with base := r} z) h enc split hide

theorem body_kept [Nonempty S.Table] (split : Bool) :
    bodyMean H enc sid E Y ρ g s h split true =
      joint H enc (fun D w => combined sid E Y ρ g H (resample H s D w) h (aux H w) split) := by
  simp only [combined,joint_comm]
  rfl

def bodyScore (T : S.Table) (split : Bool) :=
  setupScore sid E Y ρ g T s h (fun k => body T s k (difference T s h split k))

theorem body_open [Nonempty S.Table] (split : Bool) :
    bodyMean H enc sid E Y ρ g s h split false =
      joint H enc (fun D w => 𝔼 r, 𝔼 z, 𝔼 T,
        bodyScore sid E Y ρ g (withSeeds {(resample H s D w) with base := r} z) h T split) := by
  simp only [joint_comm]
  rfl

variable [∀ a, Nonempty (S.Value a)] [Nonempty S.First] [Nonempty P.Offset]
    [Nonempty (Shift P.L)] (law : enc.eval = P.encLaw) (both : Passive.BothTails P H)
    {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q) {c : ℝ} (hc : 0 < c)

include law hq hc in
omit [Nonempty (Shift P.L)] in
theorem tail_step (split : Bool) :
    |bodyMean H enc sid E Y ρ g s h split false - bodyMean H enc sid E Y ρ g s h split true| ≤
      S.tailLoss H Q c :=
  avg_le fun r => avg_le fun z =>
    tail_loss sid E Y ρ g H (withSeeds {s with base := r} z) h enc split law hq hc

def packetError (S : Shape P) (H : RowHiding P) (Q : ℕ) (c : ℝ) :=
  S.tailLoss H Q c + (2 * (Q * 2 / √(Fintype.card (Shift P.L))) + S.tailLoss H Q c)

include law hq hc both in
theorem packet_bound :
    |bodyMean H enc sid E Y ρ g s h false false -
      bodyMean H enc sid E Y ρ g s h true false| ≤ packetError S H Q c := by
  let B := bodyMean H enc sid E Y ρ g s h
  have ht := tail_step H enc sid E Y ρ g s h law hq hc
  refine (abs_sub_le _ (B false true) _).trans (add_le_add (ht false) ?_)
  refine (abs_sub_le _ (B true true) _).trans (add_le_add ?_ ((abs_sub_comm ..).le.trans (ht true)))
  unfold B
  rw [body_kept,body_kept]
  exact avg_le fun D => average_gap_le _ fun w =>
    pads_loss sid E Y ρ g H (resample H s D w) h (aux H w) both hq

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
