import QromOT.Global.Authenticated.Both
import QromOT.Global.Authenticated.Honest.Simulator
import QromOT.Global.Authenticated.Sender.Basic
import QromOT.Global.Authenticated.Receiver.ReplayCaller

/-! # One simulator for all static corruption sets

The controller is selected by the corruption set supplied by the framework.
All four use the same register layout. The adversary's own setup requests keep
their authenticated origin when the controller is attached.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.AuthenticatedOT
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq AuthenticatedLayout AuthenticatedAbsorb AuthReceiverReplayCaller
open AuthenticatedReceiver (RealAdv IdealAdv)
variable {P : Params} {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- This machine is fixed before the environment, its advice and the query budget. -/
def simulator (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    (A : RealAdv P sid AQ AR LA) : IdealAdv P sid AQ AR LA where
  Reg k := A.Reg k ⊕ ReceiverRuntime.Reg P Sid
  machine k C :=
    if C = ∅ then (compSim A (AuthenticatedHonest.simulator sid encS H)).machine k C
    else if C = {0} then (AuthSender.simulator sid keyS cfg A).machine k C
    else if C = {1} then (AuthenticatedReceiver.simulator sid encS A).machine k C
    else (compSim A (AuthenticatedBoth.relay sid)).machine k C

/-- Per-context oracle accounting for the actual joint caller. It accounts
for reads and the total number of entries submitted to programming separately.
It makes no assertion about internal computation time. -/
structure Queries (sid : Sid) (C : Finset (Fin 2)) (A : RealAdv P sid AQ AR LA)
    (Z : ScopedCaller P sid C AQ AR LA) (k : ℕ) (z : List Bool) (Q Qw : ℕ) : Prop where
  reads : OracleComp.IsCostBounded (portCost (direct (evalCost (P := P)))) (joint A C Z k z) Q
  entries : OracleComp.IsCostBounded (portCost (direct (writeCost (P := P)))) (joint A C Z k z) Qw

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem Queries.replay {sid : Sid} {C : Finset (Fin 2)} {A : RealAdv P sid AQ AR LA}
    {Z : ScopedCaller P sid C AQ AR LA} {k : ℕ} {z : List Bool} {Q Qw : ℕ}
    (h : Queries sid C A Z k z Q Qw) :
    OracleComp.IsCostBounded (portCost AuthReceiverReplay.inputCost) (joint A C Z k z) (Q + Qw) := by
  refine (h.reads.add h.entries).of_le ?_
  rintro (_ | _ | ⟨_ | ⟨_, _ | _⟩, _⟩) <;>
    simp [portCost,AuthReceiverReplay.inputCost,direct,evalCost,writeCost]

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.RowPub]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem Queries.of_callers (sid : Sid) (C : Finset (Fin 2)) (A : RealAdv P sid AQ AR LA)
    (Z : ScopedCaller P sid C AQ AR LA) (k : ℕ) (z : List Bool) (calls writes : AQ → ℕ)
    {Q Qw : ℕ}
    (ha : ∀ q st, OracleComp.IsCostBounded (portCost (direct (evalCost (P := P))))
      (((A.machine k C).handle q).run st) (calls q))
    (hw : ∀ q st, OracleComp.IsCostBounded (portCost (direct (writeCost (P := P))))
      (((A.machine k C).handle q).run st) (writes q))
    (za : OracleComp.IsCostBounded (portCost (includingAdv (evalCost (P := P)) calls)) (Z k z) Q)
    (zw : OracleComp.IsCostBounded (portCost (includingAdv (writeCost (P := P)) writes)) (Z k z) Qw) :
    Queries sid C A Z k z Q Qw :=
  ⟨joint_cost A C Z k z _ calls ha za, joint_cost A C Z k z _ writes hw zw⟩

end QromOT.BatchOT.Global.AuthenticatedOT
