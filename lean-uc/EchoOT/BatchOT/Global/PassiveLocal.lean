import EchoOT.BatchOT.Global.PassiveLocalDeterministic
import EchoOT.BatchOT.Global.PassiveRandom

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
theorem schedule (encS : ProbComp P.EncCoins) (H : RowHiding P) (κ : ℕ) (q : Schedule P)
    (T : Tables P) (v : Compact.PassiveView P) (p : Option (Phase P)) (f : BatchState P) :
    (((PassiveView.raw encS H κ).handle (.inr (.inr (query q)))).run (represent T v p f)) =
      (fun (r,a,f') => (Sum.inr r,represent T a.v (some a.phase) f')) <$>
        ProbOracleComp.sample (PassiveFlat.classical q ⟨v,p.getD .keys⟩ f) := by
  by_cases c : q = .deliver 1 ∧ p = some .correction
  · rcases c with ⟨rfl,rfl⟩
    exact correction encS H κ T v f
  by_cases d : ∃ u, q = .deliver 0 ∧ p = some (.payload u)
  · rcases d with ⟨u,rfl,rfl⟩
    exact payload encS H κ T v f u
  exact schedule_other encS H κ q T v p f (fun hq hp => c ⟨hq,hp⟩)
    (fun u hq hp => d ⟨u,hq,hp⟩)

end EchoOT.BatchOT.Global.PassiveLocal
