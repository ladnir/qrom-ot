import QromOT.Efficiency.Simulator.Receiver.Dispatch

/-! # Exact application of the receiver dispatch to the deployed runtime -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedProfile
open Turing.MultiTapeTM
open HonestQPTState (TapeFields)

section Native

variable {P : Params} {Sid : Type} [Session Sid]
    [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]
    (sid : Sid) (w : WordInterface (SimImport P Sid))
    {card : SimQuery P Sid → ℕ} (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (limit : ℕ) (encS : ProbComp P.EncCoins)

theorem receiver_dispatch_eq (q : ReceiverRuntime.Schedule P) (s : ReceiverRuntime.Memory P) :
    lowerRuntime sid w lend pos limit (sourceSchedule sid encS q s) =
      dispatchSource (fun _ : Unit => receiverPlan q s)
        (fun _ K box => (fun r => (r.1,⟨r.2,box⟩)) <$>
          lowerRuntime sid w lend pos limit (sourceKeys sid encS s.core K))
        (fun _ f5 box => (fun r => (r.1,⟨r.2,box⟩)) <$>
          lowerRuntime sid w lend pos limit (sourceCorrection sid s.core f5)) () := by
  rw [← receiver_schedule_source,receiver_plan_eq]
  cases h : receiverPlan q s <;> simp [runReceiverPlan,dispatchSource,lowerRuntime_pure,lowerRuntime_map]

end Native

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  (T : ∀ k, TapeFields (F k)) (tail : ∀ k, BitCode (I.hide k).Tail)
  (draw : Samplers I sid) (fallback : ∀ k C, NativeState I sid k C)

theorem receiver_codec_cast (k : ℕ) (x : ReceiverRuntime.Memory (F k)) :
    (codec I D sid T tail draw fallback k {1}).enc
      (cast (congrArg QMachine.State (receiver_routed_eq I sid k)).symm x) =
        word (receiverMemory (F k) (T k) (D k)) x := by
  have hn : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
  have hs : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  show word (stateCode I D sid T tail k {1}) _ = _
  simp only [stateCode,nativeCode,codeAt,hn,hs,dite_false,dite_true,word,BitCode.transfer_enc,
    Equiv.cast_apply,cast_eq]
  rfl

end QromOT.BatchOT.Global.SimQPT
