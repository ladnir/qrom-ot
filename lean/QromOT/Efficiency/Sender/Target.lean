import QromOT.Global.Authenticated.Sender.Bound
import QromOT.Security.FiatShamir.Key.Test
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-! Target-table import counts for the sender's actual key-test continuation. -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedSender

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact
open FS.KeyMemory (sampleMachine)
open OracleComp (IsCostBounded IsCostBoundedPot)

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

/-- Per activation bound includes private F4 checking and payload reads. -/
def activation (P : Params) : ℕ := 2 + 2 * ActiveReduction.reads P

theorem target_reads {W α : Type} (keyS : ProbComp P.KeyCoins) (ch : CorruptSender.Lattice.Challenge P)
    (Y : ProbOracleComp (QPorts W (FS.CutLend P) (FS.CutReply P)) α) {n : ℕ}
    (hY : IsCostBounded (portCost (fun _ => 1)) Y n) :
    IsCostBounded (portCost (fun _ => 1)) (((sampleMachine keyS ch).host W).link Y)
      (activation P * n) := by
  have hy := hY.mul_of_le (c := activation P)
    (cost' := portCost (WZ := W) (LE := FS.CutLend P) (fun _ => activation P)) (by
      rintro (_ | _ | ⟨_,_⟩) <;> simp [portCost])
  have h := QMachine.isCostBounded_host_link_of_pot (sampleMachine keyS ch) W
    (c := fun _ => activation P) (cI := fun _ => 1) (fun _ => 0) 0 (fun _ => le_rfl)
    (fun q ds => by
      rcases ds with ⟨d,s⟩
      have hh := (FS.KeyMemory.machine_bound d ch).2 q s
      have hc := isCostBounded_portCost_of_isQueryBounded (fun _ => le_rfl) hh
      rw [Nat.add_zero]
      have hd : IsCostBounded (portCost (fun _ => 1))
          (((sampleMachine keyS ch).handle q).run (d,s)) (activation P) :=
        (OracleComp.isCostBounded_map_iff _ _ _).mpr hc
      simpa only [Nat.zero_add] using
        (IsCostBoundedPot.of_isCostBounded (m := 0) (Φ := fun _ => 0) hd (fun _ => le_rfl))) hy
  simpa [Nat.add_zero, Nat.mul_comm] using h

end QromOT.BatchOT.Global.CertifiedSender
