import QromOT.Grouped.PublicBatch
/-! # Actual key-test advantages on the two sides of the honest comparison -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 340000
variable {P : Params} {S : Shape P}

namespace PublicRun
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

open Hidden (Odd Noise Masks)
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (CoreSame avg_le)
open QromOT.BatchOTq.Receiver.Rows
open PadSwap (swap realView fakeView)
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (padSet pad_disjoint set_off toggle)
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (joint resample aux mean across move_joint)

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
variable [Nonempty (Odd P)] [Nonempty P.Offset] [Nonempty P.Salt]
    [Nonempty P.OutSalt] [Nonempty S.codec.Random] (enc : ProbComp P.EncCoins)
variable [Nonempty S.Table] [Nonempty S.D] [Nonempty P.OutSeed] (key : ProbComp P.KeyCoins)
variable (fake : Bool)

def batch (f : S.Table → S.Sender → S.Receiver → PMF Bool) :=
  (𝒰 S.Table).bind fun T => (S.receiverCoins key).eval.bind fun r =>
    (S.senderCoins enc).eval.bind fun s => f T s r

def readBook (T : S.Table) (s : S.Sender) (r : S.Receiver) :=
  observeBook sid E Y ρ B s r.choice r.matrix fake T (first T r)

def experiment (act : S.Receiver → (S.Table → S.First → PMF Bool) → PMF Bool) :=
  (S.senderCoins enc).eval.bind fun s => (S.receiverCoins key).eval.bind fun r =>
    act r (observeBook sid E Y ρ B s r.choice r.matrix fake)

omit [Nonempty S.D] in
theorem batch_original :
    batch enc key (readBook sid E Y ρ B fake) =
      experiment sid E Y ρ B enc key fake
        (fun r g => Switch.original key r (fun T k _ => g T k)) := by
  have : Nonempty S.A := ⟨S.bits.symm 0⟩
  unfold batch experiment
  conv_lhs =>
    arg 2
    ext T
    rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun s => ?_)
  simp only [receiverCoins,ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,
    PMF.bind_bind,PMF.pure_bind,Switch.original,PMF.bind_const,readBook]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun b => ?_)
  rw [PMF.bind_comm]
  conv_rhs => rw [bind_comm_two]
  refine congrArg _ (funext fun y => congrArg _ (funext fun T => ?_))
  conv_rhs => rw [bind_comm_two]

variable [Nonempty P.RowPub]
def keyFee := mean enc fun s => average (S.receiverCoins key).eval fun r =>
  let a := S.bits.symm 0
  let g := observeBook sid E Y ρ B s r.choice r.matrix fake
  Switch.advantage key (Switch.test key (Switch.initial r a (fun T k _ => g T k)) ∅ a)

theorem passive_step (hp : ∀ v : P.Pad, v + v = 0) :
    |(batch enc key (readBook sid E Y ρ B fake) true).toReal -
      uniformScore sid E Y ρ B enc key fake| ≤ keyFee sid E Y ρ B enc key fake := by
  have e : uniformScore sid E Y ρ B enc key fake =
      (experiment sid E Y ρ B enc key fake (fun _ g => Switch.uniform g) true).toReal := by
    simp only [experiment,bind_apply_toReal,uniformScore,mean,average]
  rw [e,batch_original]
  unfold experiment keyFee mean
  refine bind_gap _ _ _ _ fun s => bind_gap _ _ _ _ fun r => ?_
  exact (Switch.passive key r (S.bits.symm 0) _ hp).le

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
