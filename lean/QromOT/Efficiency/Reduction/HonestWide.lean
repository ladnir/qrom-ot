import QromOT.Efficiency.Reduction.HonestNative

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Compact
open QromOT.BatchOTq.Compact.PassiveReduction QromOT.BatchOTq.Receiver.Rows
open AuthReceiverReplay SessionRouting FourPort NativeSequence Programmable

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {P : Params} {Sid W Ref : Type} [Session Sid] [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

abbrev HonestRelState (H : RowHiding P) :=
  PassiveExchange.Cache P × PassiveReduction.State H × (P.Table × P.BindTable) × CorruptSender.Lattice.Challenge P

def honestRep (H : RowHiding P) (base : FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (s : HonestPublicState H) : HonestRelState H :=
  (PassiveReads.stateMap (s.2,honestTab base),s.1,(base.main,base.bind),ch)

/-- After the original passive prefix, the four routed lane gates and the
foreign gate are exactly the raw answer, with both target patches installed. -/
theorem honestWide_warm (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (foreign : Sid → FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) (w : Writes P × Warm P) (v : PassiveReads.Small P)
    (ghost : FS.State P) (e : Scratch P Sid ↪ W) (d : DeviceState (Wires.card W) Ref Unit) :
    let M := honestPlaced encS keyS H base ch κ
    let s := honestRep H base ch (.inr w,some v)
    ProbOracleComp.runWith (M.closedCall (ReceiverWide.Register P W) Ref)
      (ReceiverWide.wideQuery (GlobalLayout.layout P Sid) sid
        (Programmable.answer (GlobalLayout.layout P Sid) {tables := foreign}) e)
      (s,ReceiverWide.prepare (P := P) d) =
    PMF.pure ((),s,ReceiverWide.prepare (P := P) (d.evolve (place (ReceiverWide.pubPos e)
      (xorGate (honestLegacyRaw H sid base foreign ch (.inr w,some v)))))) := by
  intro M st
  let t := honestPhaseTables base w.1 v
  let u := ReceiverHybridSource.readTables ghost t
  let now : Programmable.State P Sid := {tables := honestWarmTables sid base foreign w.1 v}
  have ht : FixedTables.ofState u = now.tables sid := by
    change t = Function.update foreign sid t sid
    rw [Function.update_self]
  have hf : ∀ j, j ≠ sid → now.tables j = foreign j := by
    intro j hj
    exact Function.update_of_ne hj _ _
  refine ReceiverWide.run_wideQuery (M.closedCall (ReceiverWide.Register P W) Ref) st u e
    (GlobalLayout.layout P Sid) sid {tables := foreign} now ht hf ?_ ?_ d
  · intro op ρ
    exact honestPlaced_device encS keyS H base ch κ op st ρ
  · intro h ρ
    let R := PhysicalRouting.routing (GlobalLayout.layout P Sid) sid
      (Programmable.answer (GlobalLayout.layout P Sid) {tables := foreign})
    change M.closedCall _ _ (ReceiverWide.routedHash R e h) (st,ρ) = _
    have hh := honestPlaced_hash encS keyS H base ch κ w v ghost h
      ((R.lend h).trans (ReceiverWide.placement e)) ρ
    cases h <;> exact hh



/-- Move the actual prefix draw out of the wide query, then use the warm raw answer law. -/
theorem honestWide_eval (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (foreign : Sid → FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) (s : HonestPublicState H)
    (hs : s.2.isSome → isWarm s.1)
    (ghost : FS.State P) (e : Scratch P Sid ↪ W) (d : DeviceState (Wires.card W) Ref Unit) :
    let M := honestPlaced encS keyS H base ch κ
    let go := honestRep H base ch
    ProbOracleComp.runWith (M.closedCall (ReceiverWide.Register P W) Ref)
      (ReceiverWide.wideQuery (GlobalLayout.layout P Sid) sid
        (Programmable.answer (GlobalLayout.layout P Sid) {tables := foreign}) e)
      (go s,ReceiverWide.prepare (P := P) d) =
    (honestPreparation H base ch s).bind fun r =>
      PMF.pure ((),go r,ReceiverWide.prepare (P := P) (d.evolve (place (ReceiverWide.pubPos e)
        (xorGate (honestLegacyRaw H sid base foreign ch r))))) := by
  intro M go
  let L := GlobalLayout.layout P Sid
  let raw := Programmable.answer L {tables := foreign}
  let R := PhysicalRouting.routing L sid raw
  let D := ReceiverWide.prepare (P := P) d
  let drv (x : DeviceState (Wires.card (ReceiverWide.Register P W)) Ref Unit) :=
    x.evolve (place (((R.enter .main).op.map (ReceiverWide.placement e)).wires.trans Wires.equiv.toEmbedding)
      (R.enter .main).gate)
  let out := M.closedCall (ReceiverWide.Register P W) Ref
  have hdev (t : HonestRelState H) : out (.inl ((R.enter .main).op.map (ReceiverWide.placement e))) (t,D) =
      PMF.pure ((),t,drv D) := by
    unfold out M
    rw [honestPlaced_device]
    simp only [QOp.map, Unitary.op, closedHandler_unitary, PMF.pure_map]
    rfl
  have hmain : out (ReceiverWide.routedHash R e .main) (go s,drv D) =
      ((honestPreparation H base ch s).map go).bind fun t =>
        out (ReceiverWide.routedHash R e .main) (t,drv D) := by
    rw [PMF.bind_map]
    unfold out M ReceiverWide.routedHash
    have hh := honestPlaced_split encS keyS H base ch κ .main
      ((R.lend .main).trans (ReceiverWide.placement e)) s.1 s.2 (drv D)
    refine hh.trans ?_
    apply Cslib.Probability.PMF.bind_congr_on_support _ _ _
    intro r hr
    have hc := (honestPreparation_warm base ch s hs r hr).2
    obtain ⟨sr,_ | vr⟩ := r
    · cases hc
    · rfl
  refine (hoist_wideQuery L sid raw e out (go s) ((honestPreparation H base ch s).map go)
    D drv hdev hmain).trans ?_
  rw [PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support _ _ _
  intro r hr
  obtain ⟨⟨w,hw⟩,hc⟩ := honestPreparation_warm base ch s hs r hr
  obtain ⟨sr,_ | vr⟩ := r
  · cases hc
  · dsimp only at hw
    subst sr
    exact honestWide_warm sid encS keyS H base foreign ch κ w vr ghost e d

end QromOT.BatchOT.Global.CertifiedFixed
