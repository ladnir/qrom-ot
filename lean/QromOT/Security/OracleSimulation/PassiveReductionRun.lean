module

public import QromOT.Security.OracleSimulation.PassiveReductionFirst
public import QromOT.Security.OracleSimulation.PlacedSteps
public import QromOT.Security.OracleSimulation.PatchGate

/-! # Closed execution of the compact passive lattice reduction -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.PassiveReduction

open QromOT.BatchOT QromOT.BatchOT.CorruptSender QromOT.BatchOT.Passive QromOT.BatchOTq
  QromOT.BatchOTq.Sender QromOT.BatchOTq.Passive QromOT.BatchOTq.Receiver.Rows
  Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Cslib.Crypto.Protocols.UC.Quantum.RoutedOracle

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

variable (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (H : RowHiding P)
  (law : ProbComp (Lattice.Challenge P)) (κ : ℕ)

abbrev Reg := Empty ⊕ (Empty ⊕ Empty) ⊕ Empty

noncomputable abbrev grouped := (controller encS keyS H).comp (world law κ)
noncomputable abbrev audited := (Passive.Key.R0P P encS keyS H).comp ((keyWorld P law) κ)

def rep (st : State H × (P.Table × P.BindTable) × Lattice.Challenge P) :
    Passive.Key.RState P H × Lattice.Challenge P := (inline H (st.1, st.2.1), st.2.2)

private theorem init_pair {A B C D : Type} (a : PMF A) (b : PMF B) (c : C) (f : A × B → D) :
    (b.bind fun t => a.bind fun s => PMF.pure (s,t,c)).map (fun x => (f (x.1,x.2.1),x.2.2)) =
      ((b.bind fun t => a.bind fun s => PMF.pure (s,t)).map f).bind fun u => PMF.pure (u,c) := by
  simp only [PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]

theorem init_grouped : (grouped encS keyS H law κ).init.eval.map (rep H) =
    (audited encS keyS H law κ).init.eval := by
  have h := init_eq encS keyS H
  change ((do
    let t ← (world law κ).init
    let s ← (controller encS keyS H).init
    pure (s,t) : ProbComp _).eval).map (rep H) = _
  simp only [world, QMachine.comp, keyWorld, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  erw [PMF.map_bind]
  apply congrArg _
  funext ch
  rw [← h]
  simp only [table, withOracle, QMachine.comp, ProbComp.eval_bind, ProbComp.eval_pure]
  exact init_pair _ _ ch (inline H)

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem attach_ready (T : P.Table) (Hb : P.BindTable) (ch : Lattice.Challenge P) (s : State H) :
    let r := readyValue H T Hb ch s
    r.2.attach (fun x => (r.1.main x).getD (T x)) Hb =
      Passive.Key.flatOf (inline H (s,(T,Hb))) ch := by
  cases s with
  | inl c =>
    let d := c.attach T Hb
    change (Warm.erase (Passive.Key.build H d ch)).attach
      (fun x => (passiveWrite c.n c.b c.K ch x).getD (T x)) Hb = _
    erw [← passiveBuild_table H d ch]
    rfl
  | inr t => rfl

/-- After normalization the first and later activation share the same warm handler. -/
theorem handle_grouped (q : PIdx P) (s : State H) (T : P.Table) (Hb : P.BindTable)
    (ch : Lattice.Challenge P) :
    let r := readyValue H T Hb ch s
    ((grouped encS keyS H law κ).handle q).run (s, (T,Hb),ch) =
      (fun x => (x.1.1, .inr (r.1, x.1.2), x.2)) <$>
        (below law κ (Function.Embedding.refl (Reg ⊕ RLend P q))).runFrom (step r.1 q r.2) ((T,Hb),ch) := by
  erw [QMachine.comp_handle_run_below (controller encS keyS H) (world law κ)]
  change Equiv.prodAssoc _ _ _ <$> (below law κ _).runFrom
    (ready H s >>= fun r => step r.1 q r.2 >>= fun x =>
      pure (x.1, Sum.inr (r.1,x.2))) ((T,Hb),ch) = _
  erw [Machine.runFrom_bind, run_ready, pure_bind, Machine.runFrom_bind]
  simp only [Machine.runFrom_pure, bind_pure_comp, Functor.map_map]
  rfl

def record {α : Type} (H : RowHiding P) (w : Writes P)
    (x : (α × Warm P) × (P.Table × P.BindTable) × Lattice.Challenge P) :
    α × Passive.Key.RState P H × Lattice.Challenge P :=
  (x.1.1, .running (x.1.2.attach (fun a => (w.main a).getD (x.2.1.1 a)) x.2.1.2), x.2.2)

omit [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem warm_law {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (w : Writes P) (q : PIdx P) (v : Warm P) (T : P.Table) (Hb : P.BindTable) (ch : Lattice.Challenge P)
    (e : (Empty ⊕ Empty) ⊕ RLend P q ↪ W) (d : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W)
      (record H w <$> ProbOracleComp.simulate (wireMap ((Equiv.sumCongr
        (Equiv.equivOfIsEmpty Reg (Empty ⊕ Empty)) (Equiv.refl (RLend P q))).toEmbedding.trans e))
        ((below law κ (Function.Embedding.refl (Reg ⊕ RLend P q))).runFrom (step w q v) ((T,Hb),ch))) d =
    ProbOracleComp.runWith (closedHandler W)
      ((fun x => (x.1, Passive.Key.RState.running x.2, ch)) <$> ProbOracleComp.simulate (wireMap e)
        ((pHandle q).run (v.attach (fun a => (w.main a).getD (T a)) Hb))) d := by
  let T' : P.Table := fun a => (w.main a).getD (T a)
  rcases q with ⟨i, x⟩ | z | z
  · change ProbOracleComp.runWith _ (pure (_, Passive.Key.RState.running _, ch)) d =
      ProbOracleComp.runWith _ (pure (_, Passive.Key.RState.running _, ch)) d
    exact congrArg (fun u => ProbOracleComp.runWith (closedHandler W)
      (pure (u.1, Passive.Key.RState.running u.2, ch) : ProbOracleComp (ClosedPorts W) _) d)
      (attach_input i x v dfltTable T' (fun _ => 0) Hb)
  · rfl
  · cases z with
    | deliver i =>
      simp only [step, pHandle, Machine.runFrom_map, Machine.runFrom_sample, StateT.run,
        Functor.map_map]
      erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_sample,
        ProbOracleComp.simulate_map, ProbOracleComp.simulate_sample]
      have hh := congrArg (fun p => ProbOracleComp.sample (spec := ClosedPorts W) p)
        (attach_net (.deliver i) v dfltTable T' (fun _ => 0) Hb)
      rw [ProbOracleComp.sample_map] at hh
      have hmap := congrArg (fun p => ProbOracleComp.runWith (closedHandler W)
        ((fun x : NetR P × PSt P =>
          ((Sum.inr x.1 : RSpec P (.inr (.inr (.deliver i)))),
            Passive.Key.RState.running (H := H) x.2, ch)) <$> p) d) hh
      erw [Functor.map_map, Functor.map_map]
      simp only [Functor.map_map] at hmap
      exact hmap
    | read i => rfl
    | inject i m => rfl
    | ro q =>
      cases q with
      | mainQuery =>
        let u := xorGate (typedTableAnswer (mainEnc P) (routedAddr (decode P.Addr)
          (fun x => (w.main x).isSome)) T)
        let vgate := xorGate (writeAnswer (mainEnc P) (decode P.Addr) w.main)
        let r : RSpec P (.inr (.inr (.ro .mainQuery))) × Passive.Key.RState P H × Lattice.Challenge P :=
          (Sum.inr none, .running (v.attach T' Hb), ch)
        change ProbOracleComp.runWith _ (do
          let _ ← gateCall (Function.Embedding.inr.trans e) u
          let _ ← gateCall (Function.Embedding.inr.trans e) vgate
          pure r) d =
          ProbOracleComp.runWith _ (do
            let _ ← gateCall (Function.Embedding.inr.trans e) (xorGate (mainFun P T'))
            pure r) d
        rw [run_gate_pair]
        unfold u vgate T'
        rw [write_gate, ← routedAddr_false (decode P.Addr), main_gate_eq]
      | bindQuery =>
        let u := xorGate (typedTableAnswer (bindEnc P) (routedAddr (decode P.Packet) (fun _ => false)) Hb)
        let vgate := xorGate (writeAnswer (bindEnc P) (decode P.Packet) (fun _ => none))
        let r : RSpec P (.inr (.inr (.ro .bindQuery))) × Passive.Key.RState P H × Lattice.Challenge P :=
          (Sum.inr none, .running (v.attach T' Hb), ch)
        change ProbOracleComp.runWith _ (do
          let _ ← gateCall (Function.Embedding.inr.trans e) u
          let _ ← gateCall (Function.Embedding.inr.trans e) vgate
          pure r) d =
          ProbOracleComp.runWith _ (do
            let _ ← gateCall (Function.Embedding.inr.trans e) (xorGate (bindFun P Hb))
            pure r) d
        rw [run_gate_pair]
        unfold u vgate
        have h := write_gate (bindEnc P) (decode P.Packet) (fun _ => none) Hb
        erw [h, ← routedAddr_false (decode P.Packet), bind_gate_eq]
        rfl

theorem grouped_audited : RunEq (grouped encS keyS H law κ) (audited encS keyS H law κ) := by
  apply runEq_of_placed_steps _ _ (Equiv.equivOfIsEmpty Reg (Empty ⊕ Empty)) (rep H)
    (init_grouped encS keyS H law κ)
  intro W Ref _ _ _ q e st d
  obtain ⟨s, ⟨T,Hb⟩,ch⟩ := st
  let v := readyValue H T Hb ch s
  have ht := warm_law H law κ v.1 q v.2 T Hb ch e d
  let f := (fun a : P.Addr => (v.1.main a).getD (T a))
  have hv : v.2.attach f Hb = Passive.Key.flatOf (inline H (s, T, Hb)) ch :=
    attach_ready H T Hb ch s
  erw [handle_grouped encS keyS H law κ, Passive.Key.R0P_comp_handle]
  erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_map, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_map, PMF.map_comp]
  change PMF.map _ _ = PMF.map _ (ProbOracleComp.runWith (closedHandler W)
    (ProbOracleComp.simulate (wireMap e) ((pHandle q).run (Passive.Key.flatOf (inline H (s,T,Hb)) ch))) d)
  rw [← hv]
  erw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map] at ht
  exact ht

/-- Closed-law equivalence for every challenge distribution, environment, input state and history. -/
theorem compact_audited : RunEq ((compact encS keyS H).comp ((keyWorld P law) κ))
    ((Passive.Key.R0P P encS keyS H).comp ((keyWorld P law) κ)) := by
  intro W Ref α _ _ _ Z ρ
  exact (compact_table encS keyS H law κ Z ρ).trans <|
    (QMachine.run_comp_assoc _ _ _ Z ρ).trans (grouped_audited encS keyS H law κ Z ρ)

end QromOT.BatchOTq.Compact.PassiveReduction
