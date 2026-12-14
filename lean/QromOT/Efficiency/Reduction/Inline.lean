import QromOT.Efficiency.Reduction.Dense

/-! Condition the existing KeyMemory inline computation on a fixed polynomial
deck. All target writes are reflected by the same pure table projection. -/
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open QromOT.BatchOTq CorruptSender QromOT.BatchOT.FS QromOT.BatchOT.FS.KeyMemory
open QromOT.BatchOT.FS.Seeded QromOT.BatchOT.FS.Domains

set_option backward.isDefEq.respectTransparency false

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

noncomputable def fixedInline (keyS : ProbComp P.KeyCoins) (h : Seeded.Hashes P)
    (c : Dom4 → ℕ) (seed : (seededFour h c).State) (ch : Lattice.Challenge P) :=
  { KeyMemory.inline keyS ch with
    init := do
      let d ← Coins.sample keyS
      pure (tableView ch ((d,d.initial), fixedFourTableView h c seed)) }

private theorem fixedInline_init (keyS : ProbComp P.KeyCoins) (h : Seeded.Hashes P)
    (c : Dom4 → ℕ) (seed : (seededFour h c).State) (ch : Lattice.Challenge P) :
    (((sampleMachine keyS ch).comp (fixedDenseFour h c seed)).init.eval.map (tableView ch)) =
      (fixedInline keyS h c seed ch).init.eval := by
  rw [QMachine.comp_init_eval]
  simp only [fixedDenseFour, sampleMachine, fixedInline, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind]

private theorem single_gate {W R α β : Type} [Wires W] [Fintype R] [DecidableEq R]
    {k : ℕ} (e : Fin k ↪ W) (U : Gate k) (a : α) (f : α → β) (ψ : DeviceState (Wires.card W) R Unit) :
    (ProbOracleComp.runWith (closedHandler W) (do let _ ← Compact.gateCall e U; pure a) ψ).map
      (fun x => (f x.1,x.2)) =
    ProbOracleComp.runWith (closedHandler W) (do let _ ← Compact.gateCall e U; pure (f a)) ψ := by
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,PMF.map_bind,PMF.pure_map]

private theorem double_gate {W R α β : Type} [Wires W] [Fintype R] [DecidableEq R]
    {k : ℕ} (e : Fin k ↪ W) (U V Y : Gate k) (h : V * U = Y) (a : α) (f : α → β)
    (ψ : DeviceState (Wires.card W) R Unit) :
    (ProbOracleComp.runWith (closedHandler W) (do let _ ← Compact.gateCall e U; let _ ← Compact.gateCall e V; pure a) ψ).map
      (fun x => (f x.1,x.2)) =
    ProbOracleComp.runWith (closedHandler W) (do let _ ← Compact.gateCall e Y; pure (f a)) ψ := by
  rw [Compact.run_gate_pair,h]
  exact single_gate e Y a f ψ

set_option maxHeartbeats 900000 in
theorem fixedDense_run_inline (keyS : ProbComp P.KeyCoins) (h : Seeded.Hashes P)
    (c : Dom4 → ℕ) (seed : (seededFour h c).State) (ch : Lattice.Challenge P) :
    Compact.RunEq ((sampleMachine keyS ch).comp (fixedDenseFour h c seed))
      (fixedInline keyS h c seed ch) := by
  let p : Empty ⊕ Reg ≃ Empty := Equiv.equivOfIsEmpty _ _
  apply Compact.runEq_of_placed_steps _ _ p (tableView ch) (fixedInline_init keyS h c seed ch)
  rintro W R _ _ _ q e ⟨⟨d,s⟩,⟨T,G⟩,F,H⟩ ψ
  rw [QMachine.comp_handle_run_below]
  simp only [sampleMachine,StateT.run,ProbOracleComp.simulate_map,ProbOracleComp.runWith_map,PMF.map_comp]
  rcases q with ⟨i,x⟩ | m
  · change _ = ProbOracleComp.runWith _ (ProbOracleComp.simulate _ (pure _)) ψ
    erw [map_pure,Machine.runFrom_pure,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,
      PMF.pure_map,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure]
    rfl
  · cases m with
    | read i =>
      erw [map_pure,Machine.runFrom_pure,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,
        PMF.pure_map]
      rfl
    | bind =>
      let e' := Function.Embedding.inr.trans e
      let a := (((none : Option (Message P)),d,s),((T,G),F,H))
      let f (x : (Option (Message P) × Coins P × Memory P) × ((Oracles.tables P).State)) :=
        (x.1.1,tableView ch ((x.1.2.1,x.1.2.2),x.2))
      change (ProbOracleComp.runWith (closedHandler W) (do
        let _ ← Compact.gateCall e' (xorGate (typedTableAnswer (Compact.bindEnc P) (routedAddr (decode P.Packet) (fun _ => false)) G))
        pure a) ψ).map (fun x => (f x.1,x.2)) =
        ProbOracleComp.runWith (closedHandler W) (do let _ ← Compact.gateCall e' (xorGate (bindFun P G)); pure (f a)) ψ
      rw [Compact.bind_gate_eq]
      exact single_gate e' _ a f ψ
    | first =>
      let e' := Function.Embedding.inr.trans e
      let a := (((none : Option (Message P)),d,s),((T,G),F,H))
      let f (x : (Option (Message P) × Coins P × Memory P) × ((Oracles.tables P).State)) :=
        (x.1.1,tableView ch ((x.1.2.1,x.1.2.2),x.2))
      change (ProbOracleComp.runWith (closedHandler W) (do
        let _ ← Compact.gateCall e' (xorGate (typedTableAnswer (Oracles.firstEnc P) (routedAddr (decode P.Flight1) (fun _ => false)) F))
        pure a) ψ).map (fun x => (f x.1,x.2)) =
        ProbOracleComp.runWith (closedHandler W) (do let _ ← Compact.gateCall e' (xorGate (onBits (fun K => bitVecEquiv P.wb (F K)))); pure (f a)) ψ
      rw [Oracles.firstGate]
      exact single_gate e' _ a f ψ
    | challenge =>
      let e' := Function.Embedding.inr.trans e
      let a := (((none : Option (Message P)),d,s),((T,G),F,H))
      let f (x : (Option (Message P) × Coins P × Memory P) × ((Oracles.tables P).State)) :=
        (x.1.1,tableView ch ((x.1.2.1,x.1.2.2),x.2))
      change (ProbOracleComp.runWith (closedHandler W) (do
        let _ ← Compact.gateCall e' (xorGate (typedTableAnswer (Oracles.seedEnc P) (routedAddr (decode (Digests P)) (fun _ => false)) H))
        pure a) ψ).map (fun x => (f x.1,x.2)) =
        ProbOracleComp.runWith (closedHandler W) (do let _ ← Compact.gateCall e' (xorGate (onBits (fun k => code P.Seed (H k)))); pure (f a)) ψ
      rw [Oracles.challengeGate]
      exact single_gate e' _ a f ψ
    | main =>
      let e' : Fin (bits P.Addr + P.w) ↪ W := Function.Embedding.inr.trans e
      let a := (((none : Option (Message P)),d,s),((T,G),F,H))
      let f (x : (Option (Message P) × Coins P × Memory P) × ((Oracles.tables P).State)) :=
        (x.1.1,tableView ch ((x.1.2.1,x.1.2.2),x.2))
      change (ProbOracleComp.runWith (closedHandler W) (do
        let _ ← Compact.gateCall e' (xorGate (typedTableAnswer (Compact.mainEnc P) (routedAddr (decode P.Addr) (fun x => (d.write ch x).isSome)) T))
        let _ ← Compact.gateCall e' (xorGate (Compact.writeAnswer (Compact.mainEnc P) (decode P.Addr) (d.write ch)))
        pure a) ψ).map (fun x => (f x.1,x.2)) =
        ProbOracleComp.runWith (closedHandler W) (do let _ ← Compact.gateCall e' (xorGate (mainFun P (d.table ch T))); pure (f a)) ψ
      let U := xorGate (typedTableAnswer (Compact.mainEnc P) (routedAddr (decode P.Addr) (fun x => (d.write ch x).isSome)) T)
      let V := xorGate (Compact.writeAnswer (Compact.mainEnc P) (decode P.Addr) (d.write ch))
      have he : V * U = xorGate (mainFun P (d.table ch T)) := by
        dsimp only [V,U]
        rw [Compact.write_gate,← routedAddr_false (decode P.Addr),Compact.main_gate_eq,d.table_eq]
      exact double_gate e' U V (xorGate (mainFun P (d.table ch T))) he a f ψ
    | deliver i =>
      rcases fin_two_cases i with rfl | rfl
      · erw [map_pure,Machine.runFrom_pure,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,PMF.pure_map]
        rfl
      · erw [Machine.runFrom_map,run_tickQ Empty _ (d.write ch) T G ⟨F,H⟩ true s,
          map_pure,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,PMF.pure_map]
        simp only [fixedInline,KeyMemory.inline,device,advance,tableView,retain,Coins.table_eq]
        rfl
    | inject i m =>
      rcases fin_two_cases i with rfl | rfl
      · erw [Machine.runFrom_map,run_tickQ Empty _ (d.write ch) T G ⟨F,H⟩ false {s with fromSender := some m},
          map_pure,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,PMF.pure_map]
        simp only [fixedInline,KeyMemory.inline,device,advance,tableView,retain,Coins.table_eq]
        rfl
      · erw [map_pure,Machine.runFrom_pure,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,PMF.pure_map]
        rfl


end QromOT.BatchOT.Global.CertifiedFixed
