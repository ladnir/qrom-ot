import EchoOT.BatchOT.Global.SenderWideInvariant
import EchoOT.BatchOT.Global.OTRealExecution

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.SenderWideFlat
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact FS Programmable GlobalLayout FixedTables CorruptSender ReceiverReal
open ReceiverRuntime (Schedule)
open ReceiverIndependentProgramming
variable {P : Params} {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

abbrev Mflat (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) :=
  (SenderSim.flat keyS cfg).routeCorrupt {0}

abbrev NativeDevice (P : Params) (W Ref : Type) [Wires W] [Fintype Ref] [DecidableEq Ref] :=
  DeviceState (Wires.card (ReceiverWide.Register P W)) Ref Unit

theorem closed_empty {V : Type} [Wires V] (op : QOp V)
    (ρ : DeviceState (Wires.card V) Ref Unit) :
    closedHandler (V ⊕ Empty) (.inl (op.map Function.Embedding.inl)) ρ =
      closedHandler V (.inl op) ρ := by
  have h := closedHandler_scratch (O := Empty) op ρ
  change (closedHandler V (.inl op) ρ).map (fun x => (x.1,zeroExtend x.2 0)) =
    closedHandler (V ⊕ Empty) (.inl (op.map Function.Embedding.inl)) (zeroExtend ρ 0) at h
  rw [zeroExtend_none] at h
  have hmap : (fun x : QDevice V op × DeviceState (Wires.card V) Ref Unit =>
      (x.1,zeroExtend x.2 0)) = id := by
    funext x
    rw [zeroExtend_none]
    rfl
  erw [hmap, PMF.map_id] at h
  exact h.symm

theorem local_hash (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (h : HashPort) (s : SenderSim.Joint P) :
    (((Mflat keyS cfg).handle (.inr (.inr (h.command P)))).run s) = (do
      WriteExecution.evalOn (h.wires P) (xorGate (portAnswer (SenderSetupLaw.tables s.1) h))
      pure (.inr none,s)) := by
  cases h <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem local_device_normal (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (s : SenderSim.Joint P) (op : QOp (ReceiverWide.Register P W)) (ρ : NativeDevice P W Ref) :
    QMachine.closedCall (Mflat keyS cfg) (ReceiverWide.Register P W) Ref (.inl op) (s,ρ) =
      (closedHandler (ReceiverWide.Register P W) (.inl op) ρ).map (fun (v,r) => (v,(s,r))) := by
  let M := Mflat keyS cfg
  erw [QMachine.closedCall_inl M, closed_empty op ρ]
  rfl

private def hashId (h : HashPort) : Fin (h.inputBits P + h.outputBits P) ↪ FS.lend P (h.command P) := by
  cases h <;> exact Function.Embedding.refl _

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem hashId_wires (h : HashPort) :
    (hashId (P := P) h).trans Function.Embedding.inr = h.wires P := by cases h <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem local_hash_normal (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    {a b : ℕ} (R : NativeSequence.Routing P (PhysicalRouting.Wires P a b)) (e : Fin (a+b) ↪ W)
    (s : SenderSim.Joint P) (ghost : FS.State P) (h : HashPort) (ρ : NativeDevice P W Ref) :
    QMachine.closedCall (Mflat keyS cfg) (ReceiverWide.Register P W) Ref
      (ReceiverWide.routedHash R e h) (s,ρ) =
      (closedHandler (ReceiverWide.Register P W)
        (.inl ((NativeSequence.nativeOp R (ReceiverHybridSource.readTables ghost (SenderSetupLaw.tables s.1)) h).op.map (ReceiverWide.placement e))) ρ).map
          (fun (_,r) => (Sum.inr none,(s,r))) := by
  let M := Mflat keyS cfg
  have hh := local_hash keyS cfg h s
  rw [← hashId_wires h] at hh
  unfold ReceiverWide.routedHash
  erw [call_gate M (.inr (.inr (h.command P))) ((R.lend h).trans (ReceiverWide.placement e))
    (hashId h) (xorGate (portAnswer (SenderSetupLaw.tables s.1) h)) s (.inr none) ρ hh]
  let op := (NativeSequence.nativeOp R (ReceiverHybridSource.readTables ghost (SenderSetupLaw.tables s.1)) h).op.map (ReceiverWide.placement e)
  let f : QDevice (ReceiverWide.Register P W) op × NativeDevice P W Ref →
      FS.ReceiverExchange.OuterRep P × (SenderSim.Joint P × NativeDevice P W Ref) :=
    fun x => (.inr none,(s,x.2))
  have ho : (⟨_, (hashId h).trans ((R.lend h).trans (ReceiverWide.placement e)),
      .unitary (xorGate (portAnswer (SenderSetupLaw.tables s.1) h))⟩ : QOp (ReceiverWide.Register P W)) = op := by
    cases h <;> rfl
  exact ho ▸ congrArg (PMF.map f) (closed_empty op ρ)

theorem party {V : Type} [Wires V] (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P)
    (i : Fin 2) (x : BatchInput P) (e : LP P (i,x) ↪ V) (s : SenderSim.Joint P)
    (ρ : DeviceState (Wires.card V) Ref Unit) :
    (Mflat keyS cfg).closedCall V Ref (.inr ⟨.inl (i,x),e⟩) (s,ρ) =
      PMF.pure ((SenderSim.pollParty i x s).1,(SenderSim.pollParty i x s).2,ρ) := by
  have hh : (((Mflat keyS cfg).handle (.inl (i,x))).run s) =
      pure (SenderSim.pollParty i x s) := by fin_cases i <;> rfl
  erw [QMachine.closedCall_inr,hh,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,PMF.pure_map]

private theorem flat_sample (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (q : Schedule P)
    (s : SenderSim.Joint P) :
    (((Mflat keyS cfg).handle (.inr (.inr (ReceiverPublicCaller.toClassical q).native))).run s) =
      (fun a : Option (FS.Message P) × SenderSim.Joint P => (Sum.inr a.1,a.2)) <$>
        ProbOracleComp.sample (SenderWideLaw.schedule cfg q s) := by
  change ((SenderSim.flatNet cfg (ReceiverPublicCaller.toClassical q).native s) >>= fun x =>
     pure (Sum.inr x.1,x.2)) = _
  cases q with
  | deliver i | inject i | read i =>
    fin_cases i <;> simp [SenderWideLaw.schedule,ReceiverPublicCaller.toClassical,SenderSim.flatNet,
      ReceiverFSContext.ClassicalQuery.native,bind_pure_comp]

theorem schedule (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (q : Schedule P)
    (s : SenderSim.Joint P) (ρ : NativeDevice P W Ref) :
    ProbOracleComp.runWith (QMachine.closedCall (Mflat keyS cfg) (ReceiverWide.Register P W) Ref)
      (ReceiverWide.classical (ReceiverPublicCaller.toClassical q)) (s,ρ) =
      (SenderWideLaw.schedule cfg q s).eval.map fun (r,t) => (r,t,ρ) := by
  unfold ReceiverWide.classical
  erw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,QMachine.closedCall_inr,
    flat_sample keyS cfg q s,ProbOracleComp.simulate_map,ProbOracleComp.simulate_sample,
    ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample]
  simp only [PMF.map_comp,PMF.bind_map,ProbOracleComp.runWith_pure]
  rfl

end EchoOT.BatchOT.Global.SenderWideFlat
