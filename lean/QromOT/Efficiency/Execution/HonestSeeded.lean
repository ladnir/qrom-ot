import QromOT.Efficiency.Execution.HonestCounts
import QromOT.Security.FiatShamir.FSSeededTests

/-! # Seeded target-oracle replacement in the authenticated passive key test -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace QromOT.BatchOT.Global.CertifiedHonest

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.QMachine.Parallel
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOT.FS.Domains QromOT.BatchOT.FS.Seeded
open QromOT.BatchOT.FS.ReceiverExchange QromOT.BatchOTq.Receiver.Rows RoutedOracle
open OracleComp (IsCostBounded)

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

abbrev eagerFront := (PassiveExchange.adapter (P := P)).liftRight
  (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))

abbrev seededFront (h : Seeded.Hashes P) (b : Dom4 → ℕ) :=
  ((withHashes (seededHashes h (b .first) (b .challenge))).liftRight
    (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)))

/-- The passive reduction with all four target domains polynomial-seeded. -/
abbrev seededReduction (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (h : Seeded.Hashes P) (c : Dom4 → ℕ) :=
  (seededFront h c).comp (seededPassiveRed encS keyS H h (c .main) (c .packet))

/-- Replace the four target oracle domains inside the actual passive test,
for any already absorbed four-port caller and entangled reference state. -/
theorem seeded_target_run {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref] [Fintype α]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P) (h : Seeded.Hashes P)
    (law : ProbComp (QromOT.BatchOT.CorruptSender.Lattice.Challenge P)) (k : ℕ)
    (Y : ProbOracleComp (QPorts W (SenderSim.RL P) (RSpec4 P)) α)
    {Qd : Dom4 → ℕ} (hq : ∀ d, IsCostBounded (portCost (domCost d)) Y (Qd d))
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ((seededReduction encS keyS H h (fun d => 2 * passiveHat P Qd d)).comp
      (Sender.keyWorld P law k)).run Y ρ =
    ((eagerFront.comp (Passive.Key.R0P P encS keyS H)).comp (Sender.keyWorld P law k)).run Y ρ := by
  obtain ⟨hm, hb, hf, hc⟩ := target_counts encS keyS H Y hq
  let c := fun d => 2 * passiveHat P Qd d
  let kW := Sender.keyWorld P law k
  let Bs := pair (sMain h (c .main)) (sBind h (c .packet))
  let Rs := Compact.PassiveReduction.withOracle Bs encS keyS H
  let Rt := Compact.Dispatch.passiveRed P encS keyS H
  have c_main : redCost (P := P) .main =
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0) := by
    funext i
    rcases i with _ | _ | _ <;> rfl
  have c_packet : redCost (P := P) .packet =
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1) := by
    funext i
    rcases i with _ | _ | _ <;> rfl
  have c_first : liftC (P := P) (olCost (P := P) .first) =
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) fun _ => 0)) := by
    funext i
    rcases i with _ | _ | _ | _ <;> rfl
  have c_chal : liftC (P := P) (olCost (P := P) .challenge) =
      Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1)) := by
    funext i
    rcases i with _ | _ | _ | _ <;> rfl
  rw [c_main] at hm
  rw [c_packet] at hb
  rw [c_first] at hf
  rw [c_chal] at hc

  change (((seededFront h c).comp Rs).comp kW).run Y ρ =
    ((eagerFront.comp (Passive.Key.R0P P encS keyS H)).comp kW).run Y ρ
  have split : (((seededFront h c).comp Rs).comp kW).run Y ρ =
      (((compactFront P).comp Rs).comp kW).run Y ρ := by
    refine (QMachine.run_comp_assoc _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (QMachine.run_comp_assoc _ _ _ _ _).symm
    refine (withHashes_run (challenge_within h _ (passiveHat P Qd .challenge)).symm _ _ hc _).trans ?_
    refine (withHashes_run (first_within h (passiveHat P Qd .first)).symm _ _ hf _).trans ?_
    exact withHashes_run (RunWithin.of_runEq (c := fun _ => 0) (q := 0) hashes_tables).symm _ _
      (isCostBounded_of_zero (fun i => by rcases i with _ | _ | ⟨_ | _ | _ | _, _⟩ <;> rfl) _) _
  refine split.trans ?_
  have hTab : QMachine.RunEq (pair (Compact.tableMain P) (Compact.tableBind P))
      (Compact.Dispatch.passiveOracle P) := fun Z ψ =>
    (QMachine.Parallel.congr (Compact.main_runEq P) (Compact.bind_runEq P) Z ψ).symm.trans
      (Compact.Dispatch.passiveOracle_run P Z ψ).symm
  refine (withOracle_run encS keyS H (compactFront P) ((sBind_within h (passiveHat P Qd .packet)).pair_right _)
    kW Y hb _).trans ?_
  refine (withOracle_run encS keyS H (compactFront P) ((sMain_within h (passiveHat P Qd .main)).pair_left _)
    kW Y hm _).trans ?_
  refine (withOracle_run encS keyS H (compactFront P) (RunWithin.of_runEq (c := fun _ => 0) (q := 0) hTab) kW Y
    (isCostBounded_of_zero (fun i => by rcases i with _ | _ | ⟨_ | _ | _, _⟩ <;> rfl) _) _).trans ?_
  change (((compactFront P).comp Rt).comp kW).run Y ρ = _
  refine (QMachine.run_comp_assoc _ _ _ _ _).trans ?_
  refine (PassiveReads.world (Rt.comp kW) Y ρ).trans ?_
  refine (QMachine.RunEq.comp (Compact.Dispatch.passiveRed_run P encS keyS H law k) eagerFront Y ρ).trans ?_
  exact (QMachine.run_comp_assoc _ _ _ _ _).symm

end QromOT.BatchOT.Global.CertifiedHonest
