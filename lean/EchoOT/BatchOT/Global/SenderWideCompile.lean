import EchoOT.BatchOT.Global.SenderWideFlat
import EchoOT.BatchOT.Global.ReceiverWideRun

/-! # The eager global sender shadow and the four-port ideal machine -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.SenderWideCompile
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq FS Compact FixedTables Programmable GlobalLayout CorruptSender
open SenderWideFlat (Mflat)
open SenderSetupLaw (tables)
variable {P : Params} {Sid W Ref α : Type} [Session Sid] [DecidableEq Sid] [Wires W]
  [Fintype Ref] [DecidableEq Ref] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

private def padded (x : SenderWideLaw.Joint P W Ref) :
    SenderWideLaw.Joint P (ReceiverWide.Register P W) Ref := (x.1,ReceiverWide.prepare x.2)

set_option maxHeartbeats 2000000 in
private theorem evaluation (sid : Sid) (base : Sid → Tables P) (ghost : FS.State P)
    (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (T : Tables P) (s : SenderSim.Joint P)
    (hT : tables s.1 = T) (e : Fin (addressBits P Sid + answerBits P) ↪ W)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (SenderWideLaw.call (Function.update base sid T) cfg (.inr ⟨.inr .eval,e⟩) (s,ρ)).map
        (Prod.map id padded) =
      ProbOracleComp.runWith ((Mflat keyS cfg).closedCall (ReceiverWide.Register P W) Ref)
        (ReceiverWide.wideQuery (layout P Sid) sid (answer (layout P Sid) {tables := base}) e)
        (padded (s,ρ)) := by
  let now : Programmable.State P Sid := {tables := Function.update base sid T}
  let st := ReceiverHybridSource.readTables ghost (tables s.1)
  have hst : FixedTables.ofState st = tables s.1 := rfl
  have hnow : FixedTables.ofState st = now.tables sid := by simpa [now] using hst.trans hT
  have hforeign : ∀ j, j ≠ sid → now.tables j = base j := by
    intro j hj
    simp [now,Function.update_of_ne hj]
  have he := ReceiverWide.run_wideQuery ((Mflat keyS cfg).closedCall (ReceiverWide.Register P W) Ref)
    s st e (layout P Sid) sid {tables := base} now hnow hforeign
    (SenderWideFlat.local_device_normal keyS cfg s)
    (fun h d => SenderWideFlat.local_hash_normal keyS cfg _ e s ghost h d) ρ
  change PMF.map (Prod.map id padded)
    ((closedHandler W (.inl ⟨_,e,.unitary (xorGate (answer (layout P Sid) now))⟩) ρ).map
      (fun (_,d) => ((),s,d))) = _
  erw [closedHandler_unitary,PMF.pure_map,PMF.pure_map]
  exact he.symm

/-- Starting from any native ideal state, put its four public tables at the target SID
and use the independent bank on every other SID. The caller can query before any delivery. -/
theorem fixed_run (sid : Sid) (base : Sid → Tables P) (ghost : FS.State P)
    (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (st : SenderSim.Joint P)
    (Z : ProbOracleComp (ReceiverPublicCaller.Input P Sid W) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (ProbOracleComp.runWith (SenderWideLaw.call (Function.update base sid (tables st.1)) cfg)
        Z (st,ρ)).map Prod.fst =
      (ProbOracleComp.runWith ((Mflat keyS cfg).closedCall (ReceiverWide.Register P W) Ref)
        (ReceiverPublicCaller.caller sid base Z) (st,ReceiverWide.prepare ρ)).map Prod.fst := by
  unfold ReceiverPublicCaller.caller ReceiverWide.compile ReceiverPublicCaller.relabel
  rw [ProbOracleComp.runWith_simulate,ProbOracleComp.runWith_simulate]
  apply ProbOracleComp.runWith_map_fst_of_invariant _ _ padded (fun x => tables x.1.1 = tables st.1)
  · intro q s hs r t ht
    exact (SenderWideInvariant.call _ cfg q s r t ht).trans hs
  · rintro (op | ⟨(⟨i,x⟩ | q) | ⟨⟩,e⟩) ⟨s,d⟩ hs
    · erw [ReceiverPublicCaller.relabelCall,ProbOracleComp.runWith_query,ReceiverWide.translate,
        ProbOracleComp.runWith_query,SenderWideFlat.local_device_normal,SenderWideLaw.call,PMF.map_comp]
      have h := congrArg (PMF.map (fun x : QDevice W op × DeviceState
        (Wires.card (ReceiverWide.Register P W)) Ref Unit => (x.1,s,x.2)))
        (ReceiverWide.closedHandler_prepare (P := P) op d)
      simp only [PMF.map_comp] at h
      exact h
    · erw [ReceiverPublicCaller.relabelCall,ProbOracleComp.runWith_query,ReceiverWide.translate,
        ProbOracleComp.runWith_query,SenderWideFlat.party,SenderWideLaw.call,PMF.pure_map]
      rfl
    · erw [ReceiverPublicCaller.relabelCall,ProbOracleComp.runWith_query,ReceiverWide.translate,
        SenderWideFlat.schedule,SenderWideLaw.call,PMF.map_comp]
      rfl
    · erw [ReceiverPublicCaller.relabelCall,ProbOracleComp.runWith_query,ReceiverWide.translate]
      exact evaluation sid base ghost keyS cfg (tables st.1) s hs e d
  · rfl

end EchoOT.BatchOT.Global.SenderWideCompile
