import QromOT.Efficiency.Reduction.HonestHost

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Compact
open QromOT.BatchOTq.Compact.PassiveReduction QromOT.BatchOTq.Receiver.Rows
open AuthReceiverReplay SessionRouting FourPort NativeSequence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

private def lane (h : HashPort) : Fin (h.inputBits P + h.outputBits P) ↪ FS.lend P (h.command P) := by
  cases h <;> exact Function.Embedding.refl _

/-- Exact placed one-lane law after prefix preparation. A lane changes only the
device and retains the live passive transcript, challenge, and seed view. -/
theorem honestPlaced_hash (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (w : Writes P × Warm P) (v : PassiveReads.Small P) (ghost : FS.State P)
    (h : HashPort) (e : FS.lend P (h.command P) ↪ W)
    (d : DeviceState (Wires.card W) Ref Unit) :
    let M := honestPlaced encS keyS H base ch κ
    let st := (PassiveExchange.Cache.ready (PassiveReads.attach (honestTab base) v),
      (Sum.inr w : State H),(base.main,base.bind),ch)
    let u := ReceiverHybridSource.readTables ghost (honestPhaseTables base w.1 v)
    M.closedCall W Ref (.inr ⟨.inr (.inr (h.command P)),e⟩) (st,d) =
      (closedHandler W (.inl ⟨_,(lane h).trans e,.unitary (xorGate (h.answer P u))⟩) d).map
        (fun (_,d') => (.inr none,st,d')) := by
  intro M st u
  unfold M
  rw [honestPlaced_call]
  cases h with
  | main =>
    dsimp only [st, HashPort.command]
    erw [honestAdapter_main]
    simp [u, honestPhaseTables, HashPort.answer, ReceiverHybridSource.readTables,
      lane, gateCall, closedHandler_unitary, PMF.pure_map]
    rfl
  | bind =>
    dsimp only [st, HashPort.command]
    erw [honestAdapter_bind]
    simp [u, honestPhaseTables, HashPort.answer, ReceiverHybridSource.readTables,
      lane, gateCall, closedHandler_unitary, PMF.pure_map]
    rfl
  | first =>
    dsimp only [st, HashPort.command]
    erw [honestAdapter_first]
    simp [u, honestPhaseTables, HashPort.answer, ReceiverHybridSource.readTables,
      PassiveReads.attach, honestTab, lane, gateCall, QOp.map,
      ProbOracleComp.simulate_query, closedHandler_unitary,
      PMF.pure_map]
    rfl
  | challenge =>
    dsimp only [st, HashPort.command]
    erw [honestAdapter_challenge]
    simp [u, honestPhaseTables, HashPort.answer, ReceiverHybridSource.readTables,
      PassiveReads.attach, honestTab, lane, gateCall, QOp.map,
      ProbOracleComp.simulate_query, closedHandler_unitary,
      PMF.pure_map]
    rfl

end QromOT.BatchOT.Global.CertifiedFixed
