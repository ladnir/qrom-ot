import QromOT.Efficiency.Reduction.HonestParty
import QromOT.Efficiency.Reduction.HonestInnerHash
import QromOT.Global.Receiver.WideRun

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Compact
open QromOT.BatchOTq.Compact.PassiveReduction QromOT.BatchOTq.Receiver.Rows

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The first-message lane of the warm passive adapter does not use the
six-round reducer and returns both caches intact. -/
theorem honestAdapter_first (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (st : State H) (r : PassiveExchange.Ready P) :
    ((honestAdapterMachine encS keyS H base ch κ).handle (.inr (.inr .first))).run
      (.ready r,st,(base.main,base.bind),ch) =
    (do
      let _ ← gateCall Function.Embedding.inr
        (xorGate (onBits (fun a : P.Flight1 => bitVecEquiv P.wb (r.hashes.first a))))
      pure (.inr none,.ready r,st,(base.main,base.bind),ch)) := by
  unfold honestAdapterMachine
  rw [QMachine.comp_handle_run_below, QMachine.liftRight_handle_inr]
  simp [frozen, PassiveExchange.adapter, bind_pure_comp]
  rfl

/-- The challenge lane of the warm passive adapter uses the installed
challenge table in its original placement and preserves state. -/
theorem honestAdapter_challenge (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (st : State H) (r : PassiveExchange.Ready P) :
    ((honestAdapterMachine encS keyS H base ch κ).handle (.inr (.inr .challenge))).run
      (.ready r,st,(base.main,base.bind),ch) =
    (do
      let _ ← gateCall Function.Embedding.inr
        (xorGate (onBits (fun a : Digests P => code P.Seed (r.hashes.challenge a))))
      pure (.inr none,.ready r,st,(base.main,base.bind),ch)) := by
  unfold honestAdapterMachine
  rw [QMachine.comp_handle_run_below, QMachine.liftRight_handle_inr]
  simp [frozen, PassiveExchange.adapter, bind_pure_comp]
  rfl

end QromOT.BatchOT.Global.CertifiedFixed
