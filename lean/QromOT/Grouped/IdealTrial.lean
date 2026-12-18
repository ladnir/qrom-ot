import QromOT.Grouped.Trial

/-! # Sampling the ideal tapes in transcript order -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Checkpoint
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  (E : S.Encoding Sid) (sid : Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
  (T : S.Table) (k : S.First) (z : S.Masks) (K : S.G → S.A → P.KeyCoins)
  (g : GlobalState S Sid)

variable (r : S.Receiver) (B : Base S Sid) (key : ProbComp P.KeyCoins)
  [LocalCodec S.codec] [Nonempty (S.G → S.A)] [Nonempty P.OutSeed]

def resumeIdeal (v : S.Receiver) (s : S.Sender) (h : BitVec P.wb)
    (tags : P.Check → ZMod 2) (pads : Fin P.n → P.M) (c : P.Choice) : PMF Bool :=
  E.play (plainIdeal sid {0} (Sim.single {0})) (PMF.pure
    (⟨⟨v,s,K,k,z,h,tags,pads,c⟩,.start,none,none⟩,{},fresh sid B T)) Y ρ

theorem ideal_draw (s : S.Sender) (ok : E.allowed sid {0} Y) :
    ((S.receiverCoins key).eval.bind fun v =>
      (𝒰 (BitVec P.wb)).bind fun h => (𝒰 (P.Check → ZMod 2)).bind fun tags =>
      (𝒰 (Fin P.n → P.M)).bind fun pads => (𝒰 P.Choice).bind fun c =>
        resumeIdeal E sid Y ρ T k z K B v s h tags pads c) =
      early E sid Y ρ T k z K r B true := by
  let U := patched T k z K
  let run := fun b u => once E sid Y ρ T k z K (ambient sid B) true
    (simulated U k K r b u)
  have eq (v : S.Receiver) (h tags pads c) :
      resumeIdeal E sid Y ρ T k z K B v s h tags pads c = run v.choice (v.matrix,c) :=
    continue_ideal sid T U ⟨v,s,K,k,z,h,tags,pads,c⟩ E Y ρ ok B (fun a => B (sid,a)) rfl
  have : Nonempty S.A := ⟨S.bits.symm 0⟩
  simp only [eq,receiverCoins,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,
    PMF.bind_bind,PMF.pure_bind,PMF.bind_const,early,idealRules,idealThird,PMF.bind_map]
  rfl

variable [Fintype Sid] [∀ x, Nonempty (S.Value x)] [Nonempty S.codec.Random] [Nonempty S.D]
    [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    (enc : ProbComp P.EncCoins)

theorem ideal_trial (ok : E.allowed sid {0} Y) :
    E.idealGame sid enc key {0} Y ρ =
      trial key (fun b t c a m => early E sid Y ρ t a m c r b true) := by
  unfold idealGame
  rw [ite_eq_right (by decide)]
  unfold play trial
  rw [PMF.bind_bind,setup_law sid E]
  refine congrArg _ (funext fun b => congrArg _ (funext fun t => ?_))
  simp only [Sim.init,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,
    PMF.bind_map,PMF.bind_bind,PMF.pure_bind,Function.comp_def]
  refine Eq.trans ?_ (PMF.bind_const (S.senderCoins enc).eval _)
  rw [move_four]
  refine congrArg _ (funext fun s => congrArg _ (funext fun y =>
    congrArg _ (funext fun a => congrArg _ (funext fun m => ?_))))
  have h := ideal_draw E sid Y ρ t a m (Function.curry y) r b key s ok
  simp only [resumeIdeal,play,PMF.pure_bind] at h
  exact h

end Checkpoint
end QromOT.BatchOT.Grouped.Shape.Encoding
