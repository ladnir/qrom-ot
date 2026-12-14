import EchoOT.BatchOT.Global.M6SimQPTCertificate

/-! # Sampled simulator initialization on the native private state -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPT

open Cslib Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact Receiver.Glue Receiver.Rows
open Turing.MultiTapeTM
open scoped ENNReal

variable {P : Params}

/-- Assemble the actual pre-handshake receiver state from private tape draws. -/
def receiverInitial (r : P.Row → P.L) (η : P.Salt) (d₀ d₁ : P.Offset)
    (e : P.Row → P.EncCoins) (h : BitVec P.wb) (o : Fin P.n → P.M)
    (ζ : P.OutSalt) : ReceiverRuntime.Memory P :=
  ⟨⟨r,η,(d₀,d₁,e),ζ,h,o,.wait1,none,none,none⟩,none⟩

/-- All distributions are independent. In particular the two offsets are drawn
separately, even when they use the same capped sampler. -/
def receiverDraw (r : ProbComp (P.Row → P.L)) (η : ProbComp P.Salt)
    (d : ProbComp P.Offset) (e : ProbComp (P.Row → P.EncCoins)) (h : ProbComp (BitVec P.wb))
    (o : ProbComp (Fin P.n → P.M)) (ζ : ProbComp P.OutSalt) : ProbComp (ReceiverRuntime.Memory P) := do
  let r ← r
  let η ← η
  let d₀ ← d
  let d₁ ← d
  let e ← e
  let h ← h
  let o ← o
  let ζ ← ζ
  pure (receiverInitial r η d₀ d₁ e h o ζ)

variable {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Exact separation of the native receiver sampler into independently
replaceable tape draws. -/
theorem receiver_init_eq (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ) :
    ((AuthenticatedReceiver.core sid encS).machine k {1}).init =
      receiverDraw (ProbComp.uniform _) (ProbComp.uniform _) (ProbComp.uniform _)
        (samplePi encS) (ProbComp.uniform _) (ProbComp.uniform _) (ProbComp.uniform _) := by
  change (fun core => (⟨core,none⟩ : ReceiverRuntime.Memory P)) <$> (ReceiverCore.controller encS).init = _
  simp only [ReceiverCore.controller, rowsPart, receiverDraw, receiverInitial, bind_assoc, pure_bind,
    map_bind, map_pure]

/-- Replacing only the two independent offset draws incurs two copies of the
scalar sampler's statistical error. -/
theorem receiver_offset_close (sid : Sid) (encS : ProbComp P.EncCoins) (k : ℕ)
    (d : ProbComp P.Offset) (ε : ℝ≥0∞)
    (hd : CloseTo (ProbComp.uniform P.Offset).eval d.eval ε) :
    CloseTo (((AuthenticatedReceiver.core sid encS).machine k {1}).init.eval)
      ((receiverDraw (ProbComp.uniform _) (ProbComp.uniform _) d
        (samplePi encS) (ProbComp.uniform _) (ProbComp.uniform _) (ProbComp.uniform _)).eval)
      (ε + ε) := by
  rw [receiver_init_eq]
  simp only [receiverDraw, ProbComp.eval_bind, ProbComp.eval_pure]
  refine CloseTo.bind_right _ fun r _ => ?_
  refine CloseTo.bind_right _ fun η _ => ?_
  apply hd.bind
  intro a _
  exact hd.bind_left _

end EchoOT.BatchOT.Global.M6SimQPT
