import EchoOT.BatchOT.Global.M6SimQPTExplicitPassiveLaw

/-! # Initialized native execution of the explicit passive simulator -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6SimQPTExplicit

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq AuthenticatedLayout AuthReceiverReplay AuthReceiverReplayMatch
open AuthReceiverReplayCaller CorruptSender Receiver.Rows

variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

variable [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  [Nonempty {Δ : P.L // P.π Δ = 1}]

set_option maxHeartbeats 250000 in
theorem passive_stock_run {α : Type} (d : Defaults P) (sid : Sid) (encS : ProbComp P.EncCoins)
    (H : RowHiding P) (k : ℕ) (Y : ProbOracleComp (WidePorts P Sid W (LocalL P k) (LocalR P)) α)
    (z : DeviceState (Wires.card W) Ref Unit) :
    (passiveStock sid encS H d k).run Y z = (AuthenticatedHonest.stock sid encS H k).run Y z := by
  let M := passiveStock sid encS H d k
  let N := AuthenticatedHonest.stock sid encS H k
  have hStepN : ClassicalLaw (W := W) (Ref := Ref) N (id : PassiveLocal H Sid → _)
      (AuthenticatedHonest.nativeStep sid H) (fun _ => True) :=
    fun j e u g ρ _ => AuthenticatedHonest.closedClassical sid encS H k j e u.1 u.2 g ρ
  have hiM : M.init.eval = N.init.eval.map (id : PassiveLocal H Sid → _) :=
    (passive_init_explicit d sid encS H k).trans
      ((AuthenticatedHonest.stockInit sid encS H k).symm.trans (PMF.map_id _).symm)
  have hiN : N.init.eval = N.init.eval.map (id : PassiveLocal H Sid → _) := (PMF.map_id _).symm
  have eM := closed_native_run M id (passive_setup d sid encS H k) _ (passive_classical d sid encS H k)
    (fun _ _ _ _ _ _ => trivial) N.init.eval hiM (fun _ _ => trivial) Y z
  have eN := closed_native_run N id (passive_setup_old sid encS H k) _ hStepN
    (fun _ _ _ _ _ _ => trivial) N.init.eval hiN (fun _ _ => trivial) Y z
  exact eM.trans eN.symm
end EchoOT.BatchOT.Global.M6SimQPTExplicit
