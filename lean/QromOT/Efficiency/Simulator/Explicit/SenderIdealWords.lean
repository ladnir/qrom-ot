import QromOT.Efficiency.Simulator.Explicit.IdealWords
import QromOT.Efficiency.Simulator.Explicit.SenderReadWord

/-! # Corrupt-sender status checks and first-flight writes at the native word interface -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CertifiedSimLower BasisGates SimQPT CertifiedNetworkPorts CertifiedNetworkCodecs CertifiedSetupWords
open Turing.MultiTapeTM DepWordInterface

variable {P : Params} {Sid : Type} [Session Sid]

theorem sender_stamp_ideal (sid : Sid) (q : Receiver.Sim.FQ P) :
    ProbOracleComp.simulate (Quantum.GlobalPort.stamp (AuthenticatedForward.Access sid {0}))
      (ProbOracleComp.simulate (AuthSender.redirect sid {0}) (SenderRuntime.callIdeal (Sid := Sid) q)) =
    idealDecode <$> ProbOracleComp.query
      (spec := QPorts (ReceiverRuntime.W P Sid) (SimLending P Sid) (SimImport P Sid))
      (.inr ⟨idealQuery q,idealLoan q⟩) := by
  rcases q with ⟨i,x⟩ | j
  · cases x <;> rfl
  · rfl

theorem lowerSender_ideal (sid : Sid) (w : WordInterface (SimImport P Sid))
    {card : SimQuery P Sid → ℕ} (lend : ∀ j, SimLending P Sid j ≃ Fin (card j))
    (pos : WirePos (ReceiverRuntime.W P Sid)) (limit : ℕ) (q : Receiver.Sim.FQ P) :
    lowerSender sid w lend pos limit (SenderRuntime.callIdeal (Sid := Sid) q) =
      lowerRuntime sid w lend pos limit (ReceiverRuntime.callIdeal (Sid := Sid) q) := by
  unfold lowerSender lowerRuntime
  rw [sender_stamp_ideal,receiver_stamp_ideal]

theorem sender_stamp_install (sid : Sid) (K : P.Flight1) (p : P.Row → ZMod 2 → P.Pad)
    (k : P.Row → ZMod 2 → P.Key) :
    ProbOracleComp.simulate (Quantum.GlobalPort.stamp (AuthenticatedForward.Access sid {0}))
      (ProbOracleComp.simulate (AuthSender.redirect sid {0}) (SenderRuntime.install (Sid := Sid) (.sender K p k))) =
    installDecode <$> ProbOracleComp.query
      (spec := QPorts (ReceiverRuntime.W P Sid) (SimLending P Sid) (SimImport P Sid))
      (.inr ⟨.inl (.inr (.inr (AuthSender.write K p k))),(Function.Embedding.ofIsEmpty : Empty ↪ ReceiverRuntime.W P Sid)⟩) := by
  unfold SenderRuntime.install SenderRuntime.callNet
  simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure,ProbOracleComp.simulate_query,
    AuthSender.redirect]
  rw [map_eq_pure_bind]
  rfl

variable {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

theorem sender_readiness_word (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (limit : ℕ) :
    Sender.SimS.recvReady <$> lowerSender sid ((imported D sid external).atParam k) (importedLend D sid external k)
      pos limit (SenderRuntime.callIdeal (Sid := Sid) (.inr .query)) =
    networkWord D sid external [true,false,false,false] limit (routedReady false) := by
  rw [lowerSender_ideal,lowerRuntime_ideal,qLowerWith_query_inr,ideal_loan_positions,Functor.map_map,Functor.map_map]
  exact congrArg (fun f => f <$> ProbOracleComp.query
    (spec := fun _ : (DeviceOperation ⊕ (imported D sid external).Channel) × List Bool => List Bool)
    (netChannel D sid external,networkQueryWord [true,false,false,false])) (funext fun raw =>
      (routedReady_exact D sid external false k (raw.take limit)).symm)

theorem sender_install_word (j : ℕ) (pos : WirePos (ReceiverRuntime.W (F j) Sid)) (limit : ℕ)
    (K : (F j).Flight1) (p : (F j).Row → ZMod 2 → (F j).Pad) (k : (F j).Row → ZMod 2 → (F j).Key) :
    lowerSender sid ((imported D sid external).atParam j) (importedLend D sid external j)
      pos limit (SenderRuntime.install (Sid := Sid) (.sender K p k)) =
    networkWord D sid external (true :: true :: encList (entryEnc (F j) sid) (AuthSender.write K p k))
      limit routedInstall := by
  unfold lowerSender
  rw [sender_stamp_install,ProbOracleComp.simulate_map,ProbOracleComp.simulate_query,qLowerWith_map]
  simp only [replace]
  exact congrArg (fun f => f <$> ProbOracleComp.query
    (spec := fun _ : (DeviceOperation ⊕ (imported D sid external).Channel) × List Bool => List Bool)
    (netChannel D sid external,networkQueryWord (true :: true ::
      encList (entryEnc (F j) sid) (AuthSender.write K p k)))) (funext fun raw => by
        cases h : raw.take limit with
        | nil => rfl
        | cons b xs =>
          cases b
          · rfl
          · cases xs with
            | nil => rfl
            | cons b ys => cases b <;> rfl)

end QromOT.BatchOT.Global.SimQPTExplicit
