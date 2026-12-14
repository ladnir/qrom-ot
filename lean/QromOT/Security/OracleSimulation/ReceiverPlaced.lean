module

public import QromOT.Security.OracleSimulation.ReceiverRebase
public import QromOT.Security.OracleSimulation.ReceiverHost

/-! # Coherent receiver queries in the native ideal functionality and device -/

@[expose] public section
namespace QromOT.BatchOTq.Compact.ReceiverCore

open QromOT.BatchOT QromOT.BatchOTq QromOT.BatchOTq.Receiver.Sim QromOT.BatchOTq.Compact
  Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open RoutedOracle

variable {P : Params} {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
  (κ : ℕ) (C : Finset (Fin 2))

private theorem native_gate (q : NetQ P) (e : ReceiverHost.Label P W q) {k : ℕ}
    (w : Fin k ↪ Empty ⊕ LN P q) (U : Gate k) (t : ReceiverHost.State P W Ref) :
    ReceiverHost.dev κ C q e (.inl ⟨k,w,.unitary U⟩) t =
      PMF.pure ((), t.1, t.2.evolve (Cslib.Quantum.place
        (((w.trans compWires).trans (resolve e)).trans (Wires.equiv (W := W ⊕ (Empty ⊕ Empty))).toEmbedding) U)) := by
  change ProbOracleComp.runWith _ (ProbOracleComp.query _) t = _
  erw [ProbOracleComp.runWith_query]
  change PMF.map _ (ProbOracleComp.runWith (ReceiverHost.placed e)
    ((((ReceiverHost.nativeF (P := P) κ C).below Empty (Function.Embedding.refl _)).handle
      (.inl ⟨k,w,.unitary U⟩)).run t.1) t.2) = _
  erw [QMachine.below_handle_inl, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
  change PMF.map _ (PMF.map _ (ProbOracleComp.runWith (closedHandler _)
    (ProbOracleComp.query (.inl ⟨k,_,.unitary U⟩)) t.2)) = _
  rw [ProbOracleComp.runWith_query, closedHandler_unitary, PMF.pure_map, PMF.pure_map]
  rfl

private abbrev netGate {q : NetQ P} {k : ℕ} (w : Fin k ↪ Empty ⊕ LN P q) (U : Gate k) :
    ProbOracleComp (QPorts (Empty ⊕ LN P q) (FLend P) (FSpec P)) Unit :=
  ProbOracleComp.query (spec := QPorts _ (FLend P) (FSpec P)) (.inl ⟨_,w,.unitary U⟩)

private theorem native_pair {α : Type} (q : NetQ P) (e : ReceiverHost.Label P W q) {k : ℕ}
    (w : Fin k ↪ Empty ⊕ LN P q) (U V : Gate k) (x : α) (t : ReceiverHost.State P W Ref) :
    ProbOracleComp.runWith (ReceiverHost.dev κ C q e) (do
      let _ ← netGate w U
      let _ ← netGate w V
      pure x) t =
    ProbOracleComp.runWith (ReceiverHost.dev κ C q e) (do
      let _ ← netGate w (V * U)
      pure x) t := by
  simp only [netGate, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, native_gate,
    PMF.pure_bind, ProbOracleComp.runWith_pure, map_mul, DeviceState.evolve_mul]

variable [Nonempty P.Table] [Nonempty P.Offset] [Nonempty P.Salt] [Nonempty P.OutSalt]

/-- The stateful native main and binding oracle calls agree after inserting the two stored
tables, including the locally programmed packet. The functionality's state is preserved. -/
theorem placed_ro (encS : ProbComp P.EncCoins) (κ : ℕ) (C : Finset (Fin 2))
    (g : CohQ) (e : ReceiverHost.Label P W (.ro g))
    (s : (simRt encS).State) (t : ReceiverHost.State P W Ref) :
    (ReceiverHost.action κ C (simRtEmpty encS) (.inr ⟨.ro g,e⟩) (s,t)).map
      (fun (a,s',t') => (a,inlineState encS s',t')) =
      ReceiverHost.action κ C (denseDelayed encS) (.inr ⟨.ro g,e⟩) (inlineState encS s,t) := by
  obtain ⟨m,T,Hb⟩ := s
  cases g with
  | mainQuery =>
    simp only [ReceiverHost.action, denseDelayed, StateT.run, delayedNet, revealsOpposite, ↓reduceIte]
    change PMF.map _ (PMF.map _ (ProbOracleComp.runWith (ReceiverHost.dev κ C _ e)
      (do let _ ← netGate Function.Embedding.inr (xorGate (typedTableAnswer (mainEnc P)
            (routedAddr (decode P.Addr) (fun _ => false)) T))
          pure ((Sum.inr none : PassiveR P),m,T,Hb)) t)) = _
    rw [main_gate_eq]
    simp only [simNet, netGate, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
    erw [PMF.map_comp, PMF.map_bind]
    congr 1
    funext x
    erw [PMF.pure_map]
    rfl
  | bindQuery =>
    obtain ⟨r,η,ξ,ζ,h,oM,ph,out,rOut,pg⟩ := m
    cases pg with
    | none =>
      let m : Memory P := ⟨r,η,ξ,ζ,h,oM,ph,out,rOut,none⟩
      simp only [ReceiverHost.action, denseDelayed, StateT.run, delayedNet, revealsOpposite, ↓reduceIte]
      change PMF.map _ (PMF.map _ (ProbOracleComp.runWith (ReceiverHost.dev κ C _ e)
        (do let _ ← netGate Function.Embedding.inr (xorGate (typedTableAnswer (bindEnc P)
              (routedAddr (decode P.Packet) (fun _ => false)) Hb))
            pure ((Sum.inr none : PassiveR P),m,T,Hb)) t)) = _
      rw [bind_gate_eq]
      simp only [simNet, netGate, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
      erw [PMF.map_comp, PMF.map_bind]
      congr 1
      funext x
      erw [PMF.pure_map]
      rfl
    | some pkt =>
      let m : Memory P := ⟨r,η,ξ,ζ,h,oM,ph,out,rOut,some pkt⟩
      let wr := receiverBindWrite pkt h
      simp only [ReceiverHost.action, denseDelayed, StateT.run, delayedNet, revealsOpposite, ↓reduceIte]
      change PMF.map _ (PMF.map _ (ProbOracleComp.runWith (ReceiverHost.dev κ C _ e)
        (do let _ ← netGate Function.Embedding.inr (xorGate (typedTableAnswer (bindEnc P)
              (routedAddr (decode P.Packet) (fun x => (wr x).isSome)) Hb))
            let _ ← netGate Function.Embedding.inr (xorGate (writeAnswer (bindEnc P) (decode P.Packet) wr))
            pure ((Sum.inr none : PassiveR P),m,T,Hb)) t)) = _
      erw [native_pair, receiverBindWrite_gate]
      simp only [simNet, netGate, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
      erw [PMF.map_comp, PMF.map_bind]
      congr 1
      funext x
      erw [PMF.pure_map]
      rfl

end QromOT.BatchOTq.Compact.ReceiverCore
