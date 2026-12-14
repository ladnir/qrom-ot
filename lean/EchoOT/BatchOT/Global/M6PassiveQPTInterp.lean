import EchoOT.BatchOT.Global.M6PassiveQPTFields
import EchoOT.BatchOT.Global.M6PassiveQPTAdvanceExact
import EchoOT.BatchOT.Global.M6SimQPTExplicitReceiverRead
import EchoOT.BatchOT.Global.M6SimQPTExplicitSeedWord
import EchoOT.BatchOT.Global.M6SimQPTExplicitPassive

/-! # Native oracle interpreter for a fresh passive view -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace EchoOT.BatchOT.Global.M6PassiveQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact SessionRouting ReceiverPhysicalTrigger
open M6PassiveQPTAdvance M6SimQPTExplicit M6SimQPT M6NetworkPorts M6NetworkCodecs
open M6SimLower BasisGates ReceiverHonestProgram
open Turing.MultiTapeTM ComputableInPolyTime
open M6HonestQPTReadWord M6HonestQPTRecord M6HonestQPTFrame

variable {Sid : Type} [Session Sid] {F : ℕ → Params} (D : ∀ k, Fields (F k)) (sid : Sid)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Computational.Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))

def interp (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ)
    (q : Action (F k)) :
    FunctionOracleComp (DeviceOperation ⊕ (imported D sid external).Channel) (ActionSpec (F k) q) :=
  lowerAt D sid external k pos cap (PassiveRuntime.viewAction q)

theorem lower_view (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ)
    {X : Type} (p : Code (F k) X) :
    lowerAt D sid external k pos cap (ProbOracleComp.simulate PassiveRuntime.viewAction p) =
      ProbOracleComp.simulate (interp D sid external k pos cap) p := by
  induction p using ProbOracleComp.induction with
  | pure a => simp only [ProbOracleComp.simulate_pure,lowerAt,lower_pure]
  | sample_bind n next ih =>
    simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,lowerAt,lower_bind,lower_sample]
    exact bind_congr ih
  | query_bind u next ih =>
    simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,lowerAt,lower_bind,interp]
    exact bind_congr ih

theorem interp_read (k : ℕ) (pos : WirePos (ReceiverRuntime.W (F k) Sid)) (cap : ℕ)
    (h : HashPort) (x : SessionRouting.Word (h.inputBits (F k))) :
    interp D sid external k pos cap (.inl ⟨h,x⟩) =
      lowerRuntime sid ((imported D sid external).atParam k) (importedLend D sid external k) pos cap
        (ReceiverRuntime.readNative sid h x) := by
  unfold lowerRuntime stampedRuntime
  rw [receiver_stamp_read]
  simp only [interp,PassiveRuntime.viewAction,lowerAt,M6PassiveQPTAdvance.lower,ProbOracleComp.simulate_query,
    AuthenticatedHonest.physical,ReceiverBasisRead.readWord,stampedRead,ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure,Quantum.GlobalPort.stamp,
    Cslib.Crypto.Protocols.UC.GlobalPort.install]

end EchoOT.BatchOT.Global.M6PassiveQPT
