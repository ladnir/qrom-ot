import QromOT.Global.Authenticated.Honest.Bound
import CslibFrontier.Crypto.Protocols.UC.Quantum.Potential

/-! # Challenge accounting for the authenticated passive key test -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace QromOT.BatchOT.Global.CertifiedHonest

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOTq.Passive QromOT.BatchOTq.Receiver.Rows
open OracleComp (IsCostBounded IsCostBoundedWithPotential)

variable {P : Params}
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private def remaining {H : RowHiding P} : Key.RState P H → ℕ
  | .pending _ => 1
  | .running _ => 0

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem flat_cost (H : RowHiding P) (q : PIdx P) (s : PSt P) :
    IsCostBoundedWithPotential (portCost (fun _ : Sender.KeyQ => 1)) (fun x => remaining x.2) (Key.runFlat H q s) 0 := by
  unfold Key.runFlat Sender.Key.liftFlat
  apply IsCostBoundedWithPotential.map
  change IsCostBoundedWithPotential (portCost (fun _ : Sender.KeyQ => 1)) (fun _ => 0) _ 0
  apply IsCostBoundedWithPotential.zero_iff.mpr
  have hc : portCost (WZ := Empty ⊕ RLend P q) (LE := fun _ : Sender.KeyQ => Empty)
      (fun _ => 1) = Sum.elim (fun _ : ℕ => 0) (fun r => portCost (fun _ : Sender.KeyQ => 1) (.inr r)) := by
    funext x
    cases x <;> rfl
  rw [hc]
  apply ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0) (cost := fun _ => 0)
    (cost' := fun r => (portCost (fun _ : Sender.KeyQ => 1)) (.inr r))
  · rintro (op | ⟨g,_⟩)
    · exact IsCostBounded.query _
    · exact g.elim
  · exact IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) _

private theorem reduction_step (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (q : PIdx P) (s : Key.RState P H) :
    IsCostBoundedWithPotential (portCost (fun _ : Sender.KeyQ => 1)) (fun x => remaining x.2)
      (((Key.R0P P encS keyS H).handle q).run s) (remaining s) := by
  cases s with
  | running s => exact flat_cost H q s
  | pending d =>
    change IsCostBoundedWithPotential (portCost (fun _ : Sender.KeyQ => 1)) (fun x => remaining x.2)
      (liftC Sender.KeyQ.challenge >>= fun ch => Key.runFlat H q (Key.build H d ch)) 1
    exact IsCostBoundedWithPotential.liftBind _ _ 0 (fun ch => flat_cost H q (Key.build H d ch))

/-- Linking any four-port caller to the passive reduction fetches at most
one key challenge. Local device operations and samples have zero challenge cost. -/
theorem linked_oneChallenge {W α : Type} (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (H : RowHiding P)
    (Y : ProbOracleComp (QPorts W (RLend P) (RSpec P)) α) :
    IsCostBounded (portCost (fun _ : Sender.KeyQ => 1)) (((Key.R0P P encS keyS H).host W).link Y) 1 := by
  have hY : IsCostBounded (portCost (fun _ : PIdx P => 0)) Y 0 :=
    IsCostBounded.of_forall_cost_eq_zero (fun x => by
      rcases x with _ | _ | _ <;> rfl) _
  have h := QMachine.isCostBounded_host_link_of_potential (Key.R0P P encS keyS H) W
    (c := fun _ => 0) (cI := fun _ => 1) remaining 1
    (fun s _ => by cases s <;> simp [remaining])
    (fun q s => by simpa only [Nat.zero_add] using reduction_step encS keyS H q s) hY
  simpa only [Nat.zero_add] using h

variable {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
variable [Nonempty P.RowPub]

/-- The actual authenticated passive test reads its external key challenge
at most once, even for unbounded numbers of classical caller activations. -/
theorem keyTest_one_read (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
    (k : ℕ) (z : List Bool) :
    IsCostBounded (portCost (fun _ : Sender.KeyQ => 1)) (AuthHonestLocal.keyTest sid encS keyS H A Z k z) 1 :=
  linked_oneChallenge encS keyS H _

end QromOT.BatchOT.Global.CertifiedHonest
