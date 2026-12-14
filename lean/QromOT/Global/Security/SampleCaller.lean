import QromOT.Global.Receiver.PublicCaller
import QromOT.Security.FiatShamir.Sender.Routed

/-! # One randomly sampled caller for the four-port local reductions

Sampling the independent foreign bank internally costs no target oracle queries. The computation
needed to sample or evaluate that bank is a separate runtime obligation. -/
noncomputable section
namespace QromOT.BatchOT.Global.OTSampleCaller
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Programmable
open FS.ReceiverExchange (outerPrice)

variable {P : Params} {Sid W Ref α : Type} [Session Sid] [DecidableEq Sid] [Wires W]
  [Nonempty P.Table] [Nonempty P.Seed]

def caller (sid : Sid) (Z : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α) :
    ProbOracleComp (ReceiverWide.Target P (ReceiverWide.Register P W)) α := do
  let bank ← ProbOracleComp.sample (independentTables P Sid)
  ReceiverPublicCaller.caller sid bank Z

/-- Sampling once inside the caller gives the same output law against every local machine,
including machines whose own initialization samples private data. -/
theorem run {O : Type} [Wires O] [Fintype Ref] [DecidableEq Ref]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty (FS.SenderSim.RL P)
      (FS.ReceiverExchange.RSpec4 P))
    (sid : Sid) (Z : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α)
    (ψ : DeviceState (Wires.card (ReceiverWide.Register P W)) Ref Unit) :
    M.run (caller sid Z) ψ = (independentTables P Sid).eval.bind fun b =>
      M.run (ReceiverPublicCaller.caller sid b Z) ψ := by
  simp only [QMachine.run_eq_closedCall,caller,ProbOracleComp.runWith_sample_bind,PMF.map_bind]
  exact PMF.bind_comm ..

omit [Wires W] in
theorem outer_cost (main : Bool) (sid : Sid) (Z : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α)
    {Q : ℕ} (hZ : OracleComp.IsCostBounded (portCost ReceiverPublicCaller.price) Z Q) :
    OracleComp.IsCostBounded (portCost (outerPrice main)) (caller sid Z) Q := by
  unfold caller
  let c : QOp (ReceiverWide.Register P W) ⊕
      (Σ i, FS.SenderSim.RL P i ↪ ReceiverWide.Register P W) → ℕ :=
    fun q => match q with
      | .inl _ => 0
      | .inr ⟨i,_⟩ => outerPrice main i
  have eqc : portCost (WZ := ReceiverWide.Register P W) (LE := FS.SenderSim.RL P) (outerPrice main) =
      Sum.elim (fun _ => 0) c := by
    funext q
    rcases q with _ | _ | _ <;> rfl
  rw [← Nat.zero_add Q]
  apply OracleComp.IsCostBounded.bind (m := Q) (n := 0)
  · rw [eqc]
    exact ProbOracleComp.isCostBounded_sample _ _
  · intro b
    exact ReceiverWide.compile_cost main _ _ _ _ (ReceiverPublicCaller.relabel_cost Z hZ)

omit [Wires W] in
theorem bind_cost (sid : Sid) (Z : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α)
    {Q : ℕ} (hZ : OracleComp.IsCostBounded (portCost ReceiverPublicCaller.price) Z Q) :
    OracleComp.IsCostBounded (portCost FS.routedBindCost) (caller sid Z) Q := by
  have he : @FS.routedBindCost P = outerPrice false := by
    funext q
    rcases q with _ | _ | q
    · rfl
    · rfl
    · cases q <;> rfl
  rw [he]
  exact outer_cost false sid Z hZ

end QromOT.BatchOT.Global.OTSampleCaller
