import QromOT.Efficiency.Reduction.HonestHoist
import QromOT.Global.Receiver.WideRun

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SessionRouting FourPort Programmable ReceiverWide NativeSequence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {P : Params} {Sid W Ref S : Type} {a b : ℕ}
  [DecidableEq Sid] [Wires W] [Fintype Ref]

/-- The original wide query enters its main lane first. Any classical
preparation performed by that lane may be run before the entire wide query. -/
theorem hoist_wideQuery (L : Layout P Sid a b) (sid : Sid) (foreign : Word a → Word b)
    (e : Fin (a+b) ↪ W) (H : NativeHandler P W Ref S) (s : S) (μ : PMF S)
    (d : DeviceState (Wires.card (Register P W)) Ref Unit)
    (f : DeviceState (Wires.card (Register P W)) Ref Unit →
      DeviceState (Wires.card (Register P W)) Ref Unit)
    (enter : ∀ t, let R := PhysicalRouting.routing L sid foreign
      H (.inl ((R.enter .main).op.map (placement e))) (t,d) = PMF.pure ((),t,f d))
    (main : let R := PhysicalRouting.routing L sid foreign
      H (routedHash R e .main) (s,f d) =
        μ.bind fun t => H (routedHash R e .main) (t,f d)) :
    ProbOracleComp.runWith H (wideQuery L sid foreign e) (s,d) =
      μ.bind fun t => ProbOracleComp.runWith H (wideQuery L sid foreign e) (t,d) := by
  let R := PhysicalRouting.routing L sid foreign
  let q0 := (Sum.inl ((R.enter .main).op.map (placement e)) :
    QOp (Register P W) ⊕ (Σ g, FS.SenderSim.RL P g ↪ Register P W))
  let q1 := routedHash R e .main
  let tail (_ : Target P (Register P W) q1) : ProbOracleComp (Target P (Register P W)) Unit :=
    (fun _ => ()) <$> ProbOracleComp.simulate (placeQuery e) (do
      NativeSequence.device (R.leave .main)
      NativeSequence.run R [.bind,.first,.challenge])
  have split : wideQuery L sid foreign e = (do
      let _ ← ProbOracleComp.query (spec := Target P (Register P W)) q0
      let x ← ProbOracleComp.query (spec := Target P (Register P W)) q1
      tail x) := by
    unfold wideQuery order
    simp [R, q0, q1, tail, NativeSequence.run, NativeSequence.device, placeQuery,
      routedHash, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, map_bind]
    rfl
  rw [split]
  exact hoistPreparation H q0 q1 () f tail s μ d enter main

end QromOT.BatchOT.Global.CertifiedFixed
