import EchoOT.BatchOT.Global.PassiveLocalHash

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

set_option maxHeartbeats 2500000 in
theorem schedule_other (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ) (q : Schedule P)
    (T : Tables P) (v : Compact.PassiveView P) (p : Option (Phase P)) (f : BatchState P)
    (h₁ : q = .deliver 1 → p ≠ some .correction)
    (h₀ : ∀ u, q = .deliver 0 → p ≠ some (.payload u)) :
    (((PassiveView.raw encS H κ).handle (.inr (.inr (query q)))).run (represent T v p f)) =
      (fun (r,a,f') => (Sum.inr r,represent T a.v (some a.phase) f')) <$>
        ProbOracleComp.sample (PassiveFlat.classical q ⟨v,p.getD .keys⟩ f) := by
  rw [raw_inner]
  cases q with
  | read i | inject i _ =>
    cases p with
    | none => fin_cases i <;> simp only [PassiveFlat.classical,ProbOracleComp.sample_pure,map_pure] <;> rfl
    | some ph => cases ph <;> fin_cases i <;> simp only [PassiveFlat.classical,ProbOracleComp.sample_pure,map_pure] <;> rfl
  | deliver i =>
    rcases fin_two_cases i with rfl | rfl <;> cases p with
    | none => rfl
    | some ph => cases ph <;> first | exact (h₁ rfl rfl).elim | exact (h₀ _ rfl rfl).elim | rfl

end EchoOT.BatchOT.Global.PassiveLocal
