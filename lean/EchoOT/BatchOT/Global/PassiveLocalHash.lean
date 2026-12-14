import EchoOT.BatchOT.Global.PassiveLocalBase

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.PassiveLocal
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq Compact FixedTables Programmable FS FS.ReceiverExchange
open EchoOT.BatchOTq.Passive Receiver.Rows SimP
open PassiveRuntime (Phase Active)
open ReceiverRuntime (Schedule)
variable {P : Params}

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

theorem early (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ) (q : FS.Query P)
    (T : Tables P) (v : Compact.PassiveView P) (f : BatchState P) :
    (((PassiveView.raw encS H κ).handle (.inr (.inr q))).run (represent T v none f)) =
      (((PassiveView.raw encS H κ).handle (.inr (.inr q))).run (represent T v (some .keys) f)) := by
  conv_lhs => rw [raw_inner]; erw [QMachine.comp_handle_run_below,QMachine.liftRight_handle_inr]
  conv_rhs => rw [raw_inner]; erw [QMachine.comp_handle_run_below,QMachine.liftRight_handle_inr]
  simp only [PassiveExchange.adapter,represent,cache,StateT.run,PassiveExchange.cachedNet,
    ProbOracleComp.simulate_bind,ProbOracleComp.simulate_map,Machine.runFrom_bind,Machine.runFrom_map,
    ProbOracleComp.simulate_pure,Machine.runFrom_pure,pure_bind]
  rfl

set_option maxHeartbeats 1800000 in
theorem hash (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ) (h : HashPort)
    (T : Tables P) (v : Compact.PassiveView P) (p : Option (Phase P)) (f : BatchState P) :
    (((PassiveView.raw encS H κ).handle (.inr (.inr (h.command P)))).run (represent T v p f)) = (do
      let _ ← ProbOracleComp.query (.inl ⟨_, wires h, .unitary (xorGate (portAnswer (effective T v) h))⟩)
      pure (.inr none,represent T v (activate p) f)) := by
  suffices ready : ∀ ph : Phase P,
      (((PassiveView.raw encS H κ).handle (.inr (.inr (h.command P)))).run (represent T v (some ph) f)) = (do
        let _ ← ProbOracleComp.query (.inl ⟨_,wires h,.unitary (xorGate (portAnswer (effective T v) h))⟩)
        pure (.inr none,represent T v (some ph) f)) by
    cases p with
    | none => exact (early encS H κ _ T v f).trans (ready .keys)
    | some ph => exact ready ph
  intro ph
  rw [raw_inner]
  cases ph <;> cases h <;> rfl


end EchoOT.BatchOT.Global.PassiveLocal
