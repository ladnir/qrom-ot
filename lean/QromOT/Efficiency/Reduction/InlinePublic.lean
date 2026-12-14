import QromOT.Efficiency.Reduction.DirectReplay
import QromOT.Efficiency.Reduction.InlineWide

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CorruptSender QromOT.BatchOT.FS QromOT.BatchOT.FS.KeyMemory
open QromOT.BatchOT.FS.Seeded QromOT.BatchOT.FS.Domains
open AuthenticatedLayout AuthReceiverReplay CertifiedHash SessionRouting
open AuthReceiverReplayCaller (LegacyL LegacyR)

set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref] {s : ℕ}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

noncomputable def directView (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k) (ch : Lattice.Challenge P)
    (st : Coins P × Memory P) : KeyMemory.View P :=
  let ts := directTables sidCode C sid seeds ch st.1 sid
  ((ts.main,ts.bind), ⟨ts.first,ts.challenge⟩, st.2)

noncomputable def legacyDirectStep (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) {k : Bool → ℕ} (seeds : DomainSeed sidCode C k) (ch : Lattice.Challenge P) :
    ∀ j, (Coins P × Memory P) → PMF (LegacyR P j × (Coins P × Memory P))
  | .inl (i,y), (d,m) =>
    let p := partyCall i y m
    PMF.pure (p.1, (d,p.2))
  | .inr q, st =>
    let p := advance (directView sidCode C sid seeds ch st) (ReceiverPublicCaller.toClassical q).native
    PMF.pure (p.1, (st.1,p.2))

private theorem inline_party (keyS : ProbComp P.KeyCoins) (h : Seeded.Hashes P)
    (c : Dom4 → ℕ) (seed : (seededFour h c).State) (ch : Lattice.Challenge P)
    (i : Fin 2) (y : BatchInput P) (e : LP P (i,y) ↪ W) (v : KeyMemory.View P)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (inlineRouted keyS h c seed ch).closedCall W Ref (.inr ⟨.inl (i,y),e⟩) (v,ρ) =
      PMF.pure ((partyCall i y v.2.2).1, retain v (partyCall i y v.2.2) |>.2, ρ) := by
  let K := inlineRouted keyS h c seed ch
  have hq : ((K.handle (.inl (i,y))).run v) = pure (retain v (partyCall i y v.2.2)) := by
    fin_cases i <;> rfl
  erw [QMachine.closedCall_inr K, hq, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure,
    PMF.pure_map]
  rfl

private theorem inline_schedule (keyS : ProbComp P.KeyCoins) (h : Seeded.Hashes P)
    (c : Dom4 → ℕ) (seed : (seededFour h c).State) (ch : Lattice.Challenge P)
    (q : ReceiverRuntime.Schedule P) (v : KeyMemory.View P)
    (ρ : DeviceState (Wires.card (ReceiverWide.Register P W)) Ref Unit) :
    ProbOracleComp.runWith ((inlineRouted keyS h c seed ch).closedCall
      (ReceiverWide.Register P W) Ref) (ReceiverWide.classical (ReceiverPublicCaller.toClassical q)) (v,ρ) =
      let r := advance v (ReceiverPublicCaller.toClassical q).native
      PMF.pure (r.1, (retain v r).2, ρ) := by
  let K := inlineRouted keyS h c seed ch
  have hq : ((K.handle (.inr (.inr (ReceiverPublicCaller.toClassical q).native))).run v) =
      pure (.inr (advance v (ReceiverPublicCaller.toClassical q).native).1,
        (retain v (advance v (ReceiverPublicCaller.toClassical q).native)).2) := by
    cases q <;> rfl
  unfold ReceiverWide.classical
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, QMachine.closedCall_inr K, hq,
    ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind,
    ProbOracleComp.runWith_pure]

set_option maxHeartbeats 2000000 in
/-- The fixed inlined kernel uses one direct public answer and pure party and
scheduler transitions. The comparison keeps the final quantum state and coins
representation through every adaptive legacy instruction. -/
theorem inline_legacy_run (sidCode : Sid ↪ BitString s) (C : Codecs P)
    (sid : Sid) (keyS : ProbComp P.KeyCoins) (B Q : ℕ) (t : SenderTape sidCode C B Q)
    (ch : Lattice.Challenge P) (ghost : FS.State P) (κ : ℕ)
    {α : Type} (Y : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α)
    (st : Coins P × Memory P) (ρ : DeviceState (Wires.card W) Ref Unit) :
    let seeds := bankSeedTape sidCode C (senderDegrees B Q) t
    let base := unpack (ForeignSeed.table (foreign sidCode C) (foreignSeedOf sidCode C seeds))
    let K := inlineRouted keyS (target C) (fun _ => 2 * B) (senderTapeEquiv sidCode C B Q t).1 ch
    let prepare := fun x : Runtime W Ref (Coins P × Memory P) =>
      (directView sidCode C sid seeds ch x.1, ReceiverWide.prepare (P := P) x.2)
    (ProbOracleComp.runWith (oldHandler (L := LegacyL P κ)
      (fun st => directBase sidCode C sid seeds ch st.1) (legacyDirectStep sidCode C sid seeds ch))
      Y (st,ρ)).map (Prod.map id prepare) =
    ProbOracleComp.runWith (K.closedCall (ReceiverWide.Register P W) Ref)
      (ReceiverPublicCaller.caller sid base Y) (prepare (st,ρ)) := by
  intro seeds base K prepare
  unfold ReceiverPublicCaller.caller ReceiverWide.compile ReceiverPublicCaller.relabel
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_simulate]
  apply ProbOracleComp.runWith_map_state_of_invariant _ _ prepare (fun _ => True)
  · intros; trivial
  · rintro (op | ⟨(⟨i,y⟩ | q) | ⟨⟩,e⟩) ⟨⟨d,m⟩,dv⟩ _
    · erw [ReceiverPublicCaller.relabelCall, ProbOracleComp.runWith_query, ReceiverWide.translate,
        ProbOracleComp.runWith_query, inline_device, oldHandler, PMF.map_comp]
      have h := congrArg (PMF.map (fun x : QDevice W op × DeviceState
        (Wires.card (ReceiverWide.Register P W)) Ref Unit =>
        (x.1, directView sidCode C sid seeds ch (d,m), x.2)))
        (ReceiverWide.closedHandler_prepare (P := P) op dv)
      simp only [PMF.map_comp] at h
      exact h
    · erw [ReceiverPublicCaller.relabelCall, ProbOracleComp.runWith_query, ReceiverWide.translate,
        ProbOracleComp.runWith_query, inline_party, oldHandler]
      simp only [legacyDirectStep, PMF.pure_map]
      rfl
    · erw [ReceiverPublicCaller.relabelCall, ProbOracleComp.runWith_query, ReceiverWide.translate,
        inline_schedule, oldHandler]
      simp only [legacyDirectStep, PMF.pure_map]
      rfl
    · erw [ReceiverPublicCaller.relabelCall, ProbOracleComp.runWith_query, ReceiverWide.translate,
        oldHandler, PMF.pure_map]
      exact (inline_globalEval sidCode C sid keyS B Q t ch d m ghost e dv).symm
  · trivial

end QromOT.BatchOT.Global.CertifiedFixed
