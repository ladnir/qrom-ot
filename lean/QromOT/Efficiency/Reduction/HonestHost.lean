import QromOT.Efficiency.Reduction.HonestWarmCore
import QromOT.Efficiency.Reduction.HonestPrepare
import QromOT.Efficiency.Reduction.HonestSupport
import QromOT.Efficiency.Reduction.HonestWideHoist
import QromOT.Efficiency.Reduction.HonestNarrow

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open QromOT.BatchOTq QromOT.BatchOT.FS QromOT.BatchOTq.Compact
open QromOT.BatchOTq.Compact.PassiveReduction QromOT.BatchOTq.Receiver.Rows
open AuthReceiverReplay

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
  {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

noncomputable abbrev honestPlaced (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) :=
  (honestAdapterMachine encS keyS H base ch κ).place (Equiv.equivOfIsEmpty (Empty ⊕ Reg) Empty)

theorem honestPlaced_run (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) :
    RunEq (honestPlaced encS keyS H base ch κ) (honestAdapterMachine encS keyS H base ch κ) :=
  QMachine.place_run _ _

theorem honestPlaced_device (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (op : QOp W) (st : (honestPlaced encS keyS H base ch κ).State)
    (d : DeviceState (Wires.card W) Ref Unit) :
    (honestPlaced encS keyS H base ch κ).closedCall W Ref (.inl op) (st,d) =
      (closedHandler W (.inl op) d).map (fun (v,d') => (v,st,d')) := by
  erw [QMachine.closedCall_inl, SenderWideFlat.closed_empty]
  rfl

theorem honestPlaced_call (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (q : _) (e : SenderSim.RL P q ↪ W)
    (st : (honestPlaced encS keyS H base ch κ).State)
    (d : DeviceState (Wires.card W) Ref Unit) :
    let E := Equiv.sumCongr (Equiv.equivOfIsEmpty (Empty ⊕ Reg) Empty)
      (Equiv.refl (SenderSim.RL P q))
    (honestPlaced encS keyS H base ch κ).closedCall W Ref (.inr ⟨q,e⟩) (st,d) =
      (ProbOracleComp.runWith (closedHandler (W ⊕ Empty))
        (ProbOracleComp.simulate (wireMap (E.toEmbedding.trans (resolve e)))
          (((honestAdapterMachine encS keyS H base ch κ).handle q).run st)) d).map
        fun ((a,s),d') => (a,s,d') := by
  intro E
  rw [QMachine.closedCall_inr]
  change PMF.map _ (ProbOracleComp.runWith _ (ProbOracleComp.simulate (wireMap (resolve e))
    (ProbOracleComp.simulate (wireMap E.toEmbedding) _)) d) = _
  rw [simulate_wireMap_wireMap]
  rfl

theorem honestPlaced_party (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (i : Fin 2) (y : BatchInput P) (e : LP P (i,y) ↪ W)
    (r : PassiveExchange.Cache P) (s : State H) (d : DeviceState (Wires.card W) Ref Unit) :
    (honestPlaced encS keyS H base ch κ).closedCall W Ref (.inr ⟨.inl (i,y),e⟩)
      ((r,s,(base.main,base.bind),ch),d) =
    let (w,v) := readyValue H base.main base.bind ch s
    let (a,v') := QromOT.BatchOTq.Passive.inputP i y
      (v.attach QromOT.BatchOTq.dfltTable (fun _ => 0))
    PMF.pure (a,(r,.inr (w,Warm.erase v'),(base.main,base.bind),ch),d) := by
  rw [honestPlaced_call, honestAdapter_party]
  simp only [ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure, PMF.pure_map]

/-- Classical prefix preparation is independent of the register, so it can be
factored out of an actual placed query on any of the four hash domains. -/
theorem honestPlaced_split (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (base : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P)
    (κ : ℕ) (q : FS.Query P) (e : FS.lend P q ↪ W)
    (s : State H) (front : PassiveReads.Cache P) (d : DeviceState (Wires.card W) Ref Unit) :
    let M := honestPlaced encS keyS H base ch κ
    let p := fun r s => M.closedCall W Ref (.inr ⟨.inr (.inr q),e⟩)
      ((r,s,(base.main,base.bind),ch),d)
    p (PassiveReads.stateMap (front,honestTab base)) s =
      (honestPreparation H base ch (s,front)).bind fun (s',c) =>
        p (.ready (PassiveReads.attach (honestTab base)
          (c.getD (PassiveReads.smallAt (honestTab base) none)))) s' := by
  intro M p
  unfold p M
  simp only [honestPlaced_call]
  let E := (Equiv.sumCongr (Equiv.equivOfIsEmpty (Empty ⊕ Reg) Empty)
    (Equiv.refl (FS.lend P q))).toEmbedding.trans (resolve e)
  have h := honestAdapter_split encS keyS H base ch κ s front q E d
  dsimp only at h
  have hm := congrArg (PMF.map (fun x => (x.1.1,x.1.2,x.2))) h
  rw [PMF.map_bind] at hm
  exact hm

end QromOT.BatchOT.Global.CertifiedFixed
