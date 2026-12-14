import QromOT.Efficiency.Reduction.HonestWide
import QromOT.Efficiency.Reduction.HonestPlacedSchedule
import QromOT.Efficiency.Reduction.HonestInvariant

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Compact
open QromOT.BatchOTq.Compact.PassiveReduction QromOT.BatchOTq.Receiver.Rows
open AuthReceiverReplay AuthReceiverReplayCaller

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Match the original honest wide caller, including adaptive scheduling, to
one raw answer gate on every public eval and the same classical transitions. -/
theorem honest_legacy_run {α : Type}
    (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (foreign : Sid → FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) (ghost : FS.State P)
    (Y : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α)
    (s : HonestPublicState H) (hs : honestGood s)
    (d : DeviceState (Wires.card W) Ref Unit) :
    let rep := fun x : Runtime W Ref (HonestPublicState H) =>
      (honestRep H base ch x.1,ReceiverWide.prepare (P := P) x.2)
    (ProbOracleComp.runWith (preparingHandler (L := LegacyL P κ)
      (honestPreparation H base ch) (honestLegacyRaw H sid base foreign ch)
      (honestLegacyStep H base ch)) Y (s,d)).map (Prod.map id rep) =
    ProbOracleComp.runWith ((honestPlaced encS keyS H base ch κ).closedCall
      (ReceiverWide.Register P W) Ref) (ReceiverPublicCaller.caller sid foreign Y) (rep (s,d)) := by
  intro rep
  unfold ReceiverPublicCaller.caller ReceiverWide.compile ReceiverPublicCaller.relabel
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
  apply ProbOracleComp.runWith_map_state_of_invariant _ _ rep (fun x => honestGood x.1)
  · exact fun q x hx a x' h => honestPreparing_preserves sid base foreign ch κ q x hx a x' h
  · rintro (op | ⟨(⟨i,y⟩ | q) | ⟨⟩,e⟩) ⟨st,dv⟩ h
    · erw [ReceiverPublicCaller.relabelCall, ProbOracleComp.runWith_query, ReceiverWide.translate,
        ProbOracleComp.runWith_query, honestPlaced_device, preparingHandler, oldHandler, PMF.map_comp]
      have hp := congrArg (PMF.map (fun x : QDevice W op × DeviceState
        (Wires.card (ReceiverWide.Register P W)) Ref Unit => (x.1,honestRep H base ch st,x.2)))
        (ReceiverWide.closedHandler_prepare (P := P) op dv)
      simp only [PMF.map_comp] at hp
      exact hp
    · erw [ReceiverPublicCaller.relabelCall, ProbOracleComp.runWith_query, ReceiverWide.translate,
        ProbOracleComp.runWith_query, honestPlaced_party, preparingHandler, oldHandler]
      obtain ⟨s,r⟩ := st
      simp only [honestLegacyStep, honestLocalStep, PMF.pure_map]
      rfl
    · erw [ReceiverPublicCaller.relabelCall, ProbOracleComp.runWith_query, ReceiverWide.translate]
      unfold ReceiverWide.classical
      erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, honestPlaced_schedule]
      simp only [preparingHandler, oldHandler, honestLegacyStep, PMF.map_comp, PMF.bind_map,
        ProbOracleComp.runWith_pure]
      change PMF.map _ (honestLocalStep H base ch (.inr (.inr q)) st) =
        (honestLocalStep H base ch (.inr (.inr q)) st).bind (PMF.pure ∘ _)
      rw [PMF.bind_pure_comp]
      apply congrArg (fun f => (honestLocalStep H base ch (.inr (.inr q)) st).map f)
      funext x
      rcases x with ⟨(_ | _), _, _⟩ <;> rfl
    · erw [ReceiverPublicCaller.relabelCall, ProbOracleComp.runWith_query, ReceiverWide.translate,
        honestWide_eval sid encS keyS H base foreign ch κ st h ghost e dv]
      simp only [preparingHandler, oldHandler, PMF.map_bind, PMF.pure_map]
      rfl
  · exact hs

end QromOT.BatchOT.Global.CertifiedFixed
