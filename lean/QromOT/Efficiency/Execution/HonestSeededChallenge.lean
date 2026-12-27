import QromOT.Efficiency.Execution.HonestFull
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ImportedCalls

/-! # Exactly one available challenge read in the fully seeded passive test -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace QromOT.BatchOT.Global.CertifiedHonest

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOTq.Compact.PassiveReduction
open QromOT.BatchOTq.Passive QromOT.BatchOTq.Receiver.Rows
open OracleComp (IsCostBounded IsCostBoundedWithPotential)

variable {P : Params}

private abbrev keyOnly (P : Params) :
    Sender.KeyQ ⊕ (RoutedOracle.Port P.Addr ⊕ RoutedOracle.Port P.Packet) → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 0)

private theorem port_split {ι V : Type} {L : ι → Type} (c : ι → ℕ) :
    portCost (WZ := V) (LE := L) c =
      Sum.elim (fun _ : ℕ => 0) (fun i => portCost (LE := L) c (.inr i)) := by
  funext i
  cases i <;> rfl

private theorem patched_noKey {V α : Type} (w : Writes P) (p : ProbOracleComp (ROPorts P V) α) :
    IsCostBounded (portCost (keyOnly P)) (patched w p) 0 := by
  unfold patched
  rw [port_split]
  refine ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0) (cost := fun _ => 0) ?_ ?_
  · rintro (op | ⟨q,w⟩) <;> exact IsCostBounded.query _
  · exact IsCostBounded.of_forall_cost_eq_zero (fun x => by cases x <;> rfl) _

private def left {H : RowHiding P} : State H → ℕ
  | .inl _ => 1
  | .inr _ => 0

variable [Nonempty P.Table]

private theorem ready_key {V : Type} (H : RowHiding P) (s : State H) :
    IsCostBounded (portCost (keyOnly P)) (ready (V := V) H s) (left s) := by
  cases s with
  | inr => exact .pure _ _
  | inl c =>
    unfold ready left
    have h : IsCostBounded (portCost (keyOnly P))
        (ProbOracleComp.query (spec := Ports P V)
          (.inr ⟨.inl Sender.KeyQ.challenge, (Function.Embedding.ofIsEmpty : Empty ↪ V)⟩)) 1 :=
      IsCostBounded.query _
    refine h.bind (m := 0) fun ch => ?_
    exact (patched_noKey _ _).bind (m := 0) fun v => .pure _ _

private theorem step_noKey (w : Writes P) (q : PIdx P) (s : Warm P) :
    IsCostBounded (portCost (keyOnly P)) (step w q s) 0 := by
  rcases q with _ | _ | q
  · exact .pure _ _
  · exact .pure _ _
  · cases q with
    | ro q => exact (patched_noKey _ _).bind (m := 0) fun _ => .pure _ _
    | deliver =>
      apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
      rw [port_split]
      exact ProbOracleComp.isCostBounded_sample _ _
    | read | inject => exact .pure _ _

variable [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private theorem controller_step (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (q : PIdx P) (s : State H) :
    IsCostBoundedWithPotential (portCost (keyOnly P)) (fun r => left r.2)
      (((controller encS keyS H).handle q).run s) (left s) := by
  let program := ((controller encS keyS H).handle q).run s
  have hw : IsCostBoundedWithPotential (portCost (keyOnly P)) (fun r => left r.2) program (left s + 0) := by
    refine (IsCostBoundedWithPotential.zero_iff.mpr (ready_key H s)).bind (m := 0) fun ⟨w,t⟩ => ?_
    refine (IsCostBoundedWithPotential.zero_iff.mpr (step_noKey w q t)).bind (m := 0) fun ⟨r,t'⟩ => ?_
    exact .pure _ _ le_rfl
  exact hw

/-- The read-explicit passive reduction uses at most one key challenge.
Every classical internal table read is free only in this separate charge. -/
theorem controller_oneKey {W α : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (Y : ProbOracleComp (QPorts W (RLend P) (RSpec P)) α) :
    IsCostBounded (portCost (keyOnly P)) (((controller encS keyS H).host W).link Y) 1 := by
  have hY : IsCostBounded (portCost (fun _ : PIdx P => 0)) Y 0 :=
    IsCostBounded.of_forall_cost_eq_zero (fun i => by rcases i with _ | _ | _ <;> rfl) _
  have h := QMachine.isCostBounded_host_link_of_potential (controller encS keyS H) W
    (cI := keyOnly P) left 1 (fun s _ => by cases s <;> simp [left])
    (fun q s => by simpa only [Nat.zero_add] using controller_step encS keyS H q s) hY
  simpa only [Nat.zero_add] using h


omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem keepRight_key {O W α : Type}
    (B : Parallel.Closed O (RoutedLend P) (RoutedReply P))
    (Y : ProbOracleComp (Ports P W) α) {q : ℕ}
    (hY : IsCostBounded (portCost (keyOnly P)) Y q) :
    IsCostBounded (portCost (fun _ : Sender.KeyQ => 1))
      (((Parallel.keepRight B (fun _ : Sender.KeyQ => Empty) (Sender.KeySpec P)).host W).link Y) q := by
  let M := Parallel.keepRight B (fun _ : Sender.KeyQ => Empty) (Sender.KeySpec P)
  have stepCost (j) (s : M.State) : IsCostBounded (portCost (fun _ : Sender.KeyQ => 1))
      ((M.handle j).run s) (keyOnly P j) := by
    rcases j with k | j
    · exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _
    · change IsCostBounded (portCost (fun _ : Sender.KeyQ => 1))
        (ProbOracleComp.simulate (deviceAt (Function.Embedding.refl _)) ((B.handle j).run s)) 0
      rw [port_split]
      refine ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0) (cost := fun _ => 0) ?_ ?_
      · rintro (op | ⟨i,_⟩)
        · exact IsCostBounded.query _
        · exact i.elim
      · exact IsCostBounded.of_forall_cost_eq_zero (fun i => by cases i <;> rfl) _
  have h := QMachine.isCostBounded_host_link_of_potential M W (c := keyOnly P) (cI := fun _ => 1)
    (fun _ => 0) 0 (fun _ _ => le_rfl) (fun j s => by
      exact IsCostBoundedWithPotential.zero_iff.mpr (stepCost j s)) hY
  simpa only [Nat.add_zero] using h

open QromOT.BatchOT.FS.Domains QromOT.BatchOT.FS.Seeded
open QromOT.BatchOT.FS.ReceiverExchange (RSpec4)

theorem seededReduction_oneKey {W α : Type} (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (H : RowHiding P) (h : Hashes P) (c : Dom4 → ℕ)
    (Y : ProbOracleComp (QPorts W (QromOT.BatchOT.FS.SenderSim.RL P) (RSpec4 P)) α) :
    IsCostBounded (portCost (fun _ : Sender.KeyQ => 1))
      (((seededReduction encS keyS H h c).host W).link Y) 1 := by
  unfold seededReduction
  erw [QMachine.host_comp_link, Machine.link_comp]
  apply portCost_simulate_wireMap
  erw [QMachine.host_comp_link, Machine.link_comp]
  apply portCost_simulate_wireMap
  exact keepRight_key _ _ (controller_oneKey encS keyS H _)

variable {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
variable [Nonempty P.RowPub]

/-- Seeding all tables and allowing arbitrary adaptive replay do not add
any read of the external key challenge. -/
theorem fullySeededKeyTest_one_read (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (h : Hashes P) (foreign : ForeignSeed.Hashes P Sid)
    (A : AuthenticatedReceiver.RealAdv P sid AQ AR LA)
    (Z : AuthHonestLocal.Env (P := P) (AQ := AQ) (AR := AR) (LA := LA) sid ∅)
    (budget : ℕ → ℕ) (k : ℕ) (z : List Bool) :
    IsCostBounded (portCost (fun _ : Sender.KeyQ => 1))
      (fullySeededKeyTest sid encS keyS H h foreign A Z budget k z) 1 :=
  seededReduction_oneKey encS keyS H h _ _

end QromOT.BatchOT.Global.CertifiedHonest
