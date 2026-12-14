module

public import QromOT.Security.OracleSimulation.ActiveReductionRun

/-! # Native active reduction equivalence for the three oracle backends -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.ActiveReduction

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOTq.Sender Cslib Cslib.Quantum
  Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
  Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable {P : Params} [Nonempty P.Table] [Nonempty P.OutSeed]
  (cfg : SimConfig P) (law : ProbComp (Lattice.Challenge P)) (κ : ℕ)

include cfg in
theorem run_receive {L V : Type} (e : Reg ⊕ L ↪ V) (d : Data P) (s : Live P) (m : Flight P) :
    (below law κ e).runFrom (receiveFlight d.c (s.warm d) m) ((d.T,d.v,d.B),d.ch) =
      pure (((receive d s m).1, (receive d s m).2.warm d), ((d.T,d.v,d.B),d.ch)) := by
  unfold receiveFlight
  erw [Machine.runFrom_bind, run_receiver, pure_bind]
  have hv := receive_visible cfg d s m
  change receiverOn (effective d.c (s.warm d) d.T d.v) d.B (s.warm d).recv m = _ at hv
  rw [hv]
  have h : {s.warm d with recv := ((receive d s m).2.warm d).recv, refreshed := spent s m} =
      (receive d s m).2.warm d := by
    change Warm.mk _ _ s.sout _ = Warm.mk _ _ (receive d s m).2.sout _
    rw [receive_sout]
    rfl
  exact congrArg (fun z => (pure (((receive d s m).1,z), ((d.T,d.v,d.B),d.ch)) :
    ProbOracleComp (ClosedPorts V) _)) h

def ClassicalPort (q : RIdx P) : Prop :=
  match q with
  | .inr (.inr (.ro _)) => False
  | _ => True

include cfg in
theorem run_classical (d : Data P) (s : Live P) (q : RIdx P) (hq : ClassicalPort q) :
    (below law κ (Function.Embedding.refl (Reg ⊕ RLend P q))).runFrom (step d.c (s.warm d) q)
        ((d.T,d.v,d.B),d.ch) =
      pure (((next d s q).1, (next d s q).2.warm d), ((d.T,d.v,d.B),d.ch)) := by
  rcases q with ⟨i,x⟩ | a | q
  · have h := party_warm d s i x
    by_cases hi : i = 0
    · simp only [ite_eq_left hi] at h
      simp only [step, ite_eq_left hi]
      exact congrArg (fun t => (pure (t, ((d.T,d.v,d.B),d.ch)) :
        ProbOracleComp (ClosedPorts (Reg ⊕ RLend P (.inl (i,x)))) _)) h.symm
    · simp only [ite_eq_right hi] at h
      simp only [step, ite_eq_right hi]
      exact congrArg (fun t => (pure (t, ((d.T,d.v,d.B),d.ch)) :
        ProbOracleComp (ClosedPorts (Reg ⊕ RLend P (.inl (i,x)))) _)) h.symm
  · rfl
  · cases q with
    | read i => rfl
    | ro o => exact False.elim hq
    | inject i m =>
      by_cases hi : i = 0
      · simp only [step, next, network, ite_eq_left hi]
        erw [Machine.runFrom_map, run_receive cfg law κ _ d {s with sout := some m} m, map_pure]
        rfl
      · simp only [step, next, network, ite_eq_right hi]
        rfl
    | deliver i =>
      by_cases hi : i = 1
      · have hp : (s.warm d).recv.phase = s.phase := rfl
        have ho : (s.warm d).sout = s.sout := rfl
        cases hph : s.phase <;> cases hso : s.sout <;>
          simp only [step, next, network, ite_eq_left hi, hp, ho, hph, hso] <;>
          first | rfl |
            (erw [Machine.runFrom_map, run_receive cfg law κ, map_pure]; rfl)
      · simp only [step, next, network, ite_eq_right hi]
        rfl

variable [Nonempty P.Seed] (keyS : ProbComp P.KeyCoins)

theorem grouped_handle (d : Data P) (o : Option (Live P)) (q : RIdx P) :
    ((grouped keyS law κ).handle q).run (toSmall (d,o)) =
      (fun x => (x.1.1, (d.c,some x.1.2), x.2)) <$>
        (below law κ (Function.Embedding.refl (Reg ⊕ RLend P q))).runFrom
          (step d.c ((o.getD Live.start).warm d) q) ((d.T,d.v,d.B),d.ch) := by
  erw [QMachine.comp_handle_run_below (controller keyS) (world law κ)]
  cases o with
  | none =>
    erw [Machine.runFrom_bind]
    change Equiv.prodAssoc _ _ _ <$> (below law κ _).runFrom (step d.c (Warm.start d.c d.ch) q >>=
      fun x => pure (x.1, (d.c, some x.2))) ((d.T,d.v,d.B),d.ch) = _
    erw [Machine.runFrom_bind]
    simp only [Machine.runFrom_pure, bind_pure_comp, Functor.map_map]
    rfl
  | some s =>
    change Equiv.prodAssoc _ _ _ <$> (below law κ _).runFrom (step d.c (s.warm d) q >>=
      fun x => pure (x.1, (d.c, some x.2))) ((d.T,d.v,d.B),d.ch) = _
    erw [Machine.runFrom_bind]
    simp only [Machine.runFrom_pure, bind_pure_comp, Functor.map_map]
    rfl

omit [Nonempty P.Table] [Nonempty P.OutSeed] [Nonempty P.Seed] in
private theorem gate_classical (d : Data P) (s : Live P) (q : RIdx P) (h : ClassicalPort q) :
    gate d s q = pure () := by
  rcases q with a | a | z
  · rfl
  · rfl
  · cases z <;> first | rfl | exact False.elim h

include cfg in
set_option maxHeartbeats 1600000 in
theorem joint_small : RunEq (joint keyS law) (grouped keyS law κ) := by
  apply runEq_of_placed_steps _ _ (Equiv.equivOfIsEmpty (Empty ⊕ Empty) Reg) toSmall
    (small_init keyS law κ)
  intro W Ref _ _ _ q e j ρ
  obtain ⟨d,o⟩ := j
  let s := o.getD Live.start
  let f (x : RSpec P q × Joint P) := (x.1, toSmall x.2)
  let e' := (Equiv.sumCongr (Equiv.equivOfIsEmpty (Empty ⊕ Empty) Reg)
    (Equiv.refl (RLend P q))).toEmbedding.trans e
  change PMF.map (Prod.map f id) (ProbOracleComp.runWith (closedHandler W)
    (ProbOracleComp.simulate (wireMap e') (((joint keyS law).handle q).run (d,o))) ρ) = _
  erw [← ProbOracleComp.runWith_map, grouped_handle law κ keyS d o]
  by_cases hc : ClassicalPort q
  · erw [run_classical cfg law κ d s q hc]
    change ProbOracleComp.runWith _ (f <$> ProbOracleComp.simulate (wireMap e')
      (gate d s q >>= fun _ => pure ((next d s q).1, (d,some (next d s q).2)))) ρ = _
    rw [gate_classical d s q hc]
    rfl
  · rcases q with a | a | z
    · exact False.elim (hc trivial)
    · exact False.elim (hc trivial)
    cases z with
    | read | inject | deliver => exact False.elim (hc trivial)
    | ro qo =>
      cases qo with
      | mainQuery =>
        let slice := (s.warm d).slice d.c
        let wr := activeWrite d.c.n d.c.b d.c.k d.ch
        let emb := Function.Embedding.inr.trans e
        let r : RSpec P (.inr (.inr (.ro .mainQuery))) × (Coins P × Option (Warm P)) ×
            (P.Table × P.Table × P.BindTable) × Lattice.Challenge P :=
          (.inr none, (d.c,some (s.warm d)), ((d.T,d.v,d.B),d.ch))
        change ProbOracleComp.runWith _ (do
          let _ ← gateCall emb (xorGate (mainFun P (effective d.c (s.warm d) d.T d.v)))
          pure r) ρ =
          ProbOracleComp.runWith _ (do
            let _ ← gateCall emb (xorGate (typedTableAnswer (mainEnc P) (routedAddr (decode P.Addr)
              (fun x => slice x || (wr x).isSome)) d.T))
            let _ ← gateCall emb (xorGate (typedTableAnswer (mainEnc P) (routedAddr (decode P.Addr)
              (fun x => !slice x)) d.v))
            let _ ← gateCall emb (xorGate (writeAnswer (mainEnc P) (decode P.Addr)
              (fun x => if slice x then none else wr x)))
            pure r) ρ
        symm
        rw [run_gate_triple emb _ _ _ r ρ, route_refresh_write, ← routedAddr_false (decode P.Addr),
          main_gate_eq]
        rfl
      | bindQuery =>
        let emb := Function.Embedding.inr.trans e
        let r : RSpec P (.inr (.inr (.ro .bindQuery))) × (Coins P × Option (Warm P)) ×
            (P.Table × P.Table × P.BindTable) × Lattice.Challenge P :=
          (.inr none, (d.c,some (s.warm d)), ((d.T,d.v,d.B),d.ch))
        change ProbOracleComp.runWith _ (do
          let _ ← gateCall emb (xorGate (bindFun P d.B))
          pure r) ρ =
          ProbOracleComp.runWith _ (do
            let _ ← gateCall emb (xorGate (typedTableAnswer (bindEnc P)
              (routedAddr (decode P.Packet) (fun _ => false)) d.B))
            pure r) ρ
        symm
        rw [bind_gate_eq]

/-- Equality of the active compact lattice reduction and the audited reduction, after
closing against any challenge distribution and before choosing an environment. -/
theorem compact_audited : RunEq ((compact keyS).comp ((keyWorld P law) κ))
    ((Key.R0 P keyS cfg).comp ((keyWorld P law) κ)) := by
  intro W Ref α _ _ _ Z ρ
  exact (compact_table keyS law κ Z ρ).trans <|
    (QMachine.run_comp_assoc _ _ _ Z ρ).trans <|
      (joint_small cfg law κ keyS Z ρ).symm.trans (joint_old keyS cfg law κ Z ρ)

end QromOT.BatchOTq.Compact.ActiveReduction
