import QromOT.Security.FiatShamir.Key.Controller

/-! # Projecting the dense-table key experiment onto its receiver state -/
noncomputable section
namespace QromOT.BatchOT.FS.KeyMemory
open CorruptSender
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
variable {P : Params}

abbrev View (P : Params) := (P.Table × P.BindTable) × Hashes P × Memory P
def view (s : State P) : View P := ((s.T,s.bind),s.H,project s)

def advance (v : View P) (q : Query P) : Option (Message P) × Memory P :=
  let s := v.2.2
  match q with
  | .read i => (if i = 0 then s.fromSender else s.fromReceiver,s)
  | .deliver i => if i = 0 then (none,s) else tickAt v.1.1 v.1.2 v.2.1 true s
  | .inject i m => if i = 0 then tickAt v.1.1 v.1.2 v.2.1 false {s with fromSender := some m} else (none,s)
  | _ => (none,s)

def device (v : View P) : (q : Query P) → ProbOracleComp (ClosedPorts (Empty ⊕ lend P q)) Unit
  | .main => Compact.gateCall Function.Embedding.inr (xorGate (mainFun P v.1.1))
  | .bind => Compact.gateCall Function.Embedding.inr (xorGate (bindFun P v.1.2))
  | .first => Compact.gateCall Function.Embedding.inr (xorGate (onBits (fun K => bitVecEquiv P.wb (v.2.1.first K))))
  | .challenge => Compact.gateCall Function.Embedding.inr (xorGate (onBits (fun a => code P.Seed (v.2.1.challenge a))))
  | _ => pure ()

def retain (v : View P) {α : Type} (r : α × Memory P) : α × View P := (r.1,v.1,v.2.1,r.2)

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
def inline (keyS : ProbComp P.KeyCoins) (ch : Lattice.Challenge P) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (CutLend P) (CutReply P) where
  State := View P
  init := do
    let d ← Coins.sample keyS
    let st ← (Oracles.tables P).init
    return ((d.table ch st.1.1,st.1.2),⟨st.2.1,st.2.2⟩,d.initial)
  handle
    | .inl (i,x) => fun v => pure (retain v (partyCall i x v.2.2))
    | .inr q => fun v => do
      let _ ← device v q
      return retain v (advance v q)

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
private theorem tick_view (s : State P) (b : Bool) :
    retain (view s) (tickAt s.T s.bind s.H b (project s)) = Prod.map id view (receiverStep b s) := by
  rw [tickAt_eq]
  unfold receiverStep
  split <;> repeat' first | rfl | split

variable [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

theorem inline_run (hpad : ∀ x : P.Pad, x+x=0) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (κ : ℕ) (ch : Lattice.Challenge P) :
    Compact.RunEq (challengeMachine encS keyS κ ch) (inline keyS ch) := by
  intro W Ref α _ _ _ Z ψ
  apply QMachine.run_eq_of_map _ _ view _ _ Z ψ
  · symm
    exact (initialLaw hpad encS keyS ch).trans (by
      simp only [inline,ProbComp.eval_bind,ProbComp.eval_pure,PMF.map]
      rfl)
  · intro q s
    cases q with
    | inl p =>
      obtain ⟨i,x⟩ := p
      change Prod.map id view <$> pure (party {0} i x s) = pure (retain (view s) (partyCall i x (project s)))
      erw [map_pure,partyCall_eq i x s]
      rcases fin_two_cases i with rfl | rfl
      · rfl
      · cases x with
        | send => rfl
        | choose => cases hc : s.choice <;> simp [party,retain,view,hc]; rfl
        | query => cases hp : s.receiver <;> simp [party,retain,view,hp] <;> rfl
    | inr q =>
      cases q with
      | main | bind | first | challenge | read => rfl
      | deliver i =>
        rcases fin_two_cases i with rfl | rfl
        · rfl
        · change Prod.map id view <$> pure (receiverStep true s) = pure (retain (view s) _)
          erw [map_pure,← tick_view]
          rfl
      | inject i m =>
        rcases fin_two_cases i with rfl | rfl
        · let u := {s with fromSender := some m}
          change Prod.map id view <$> pure (receiverStep false u) = pure (retain (view s) _)
          erw [map_pure,← tick_view]
          rfl
        · rfl

def tableView (ch : Lattice.Challenge P) (v : (Coins P × Memory P) ×
    (P.Table × P.BindTable) × (P.Flight1 → BitVec P.wb) × (Digests P → P.Seed)) : View P :=
  ((v.1.1.table ch v.2.1.1,v.2.1.2),(⟨v.2.2.1,v.2.2.2⟩ : Hashes P),v.1.2)

omit [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem table_init (keyS : ProbComp P.KeyCoins) (ch : Lattice.Challenge P) :
    (((sampleMachine keyS ch).comp (Oracles.tables P)).init.eval.map (tableView ch)) =
      (inline keyS ch).init.eval := by
  rw [QMachine.comp_init_eval]
  simp only [sampleMachine,inline,ProbComp.eval_bind,ProbComp.eval_map,ProbComp.eval_pure,
    PMF.map,Function.comp_apply,PMF.bind_bind,PMF.pure_bind]
  rw [PMF.bind_comm]
  erw [PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext d
  erw [PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext st
  erw [PMF.pure_bind]
  rfl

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

omit [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
set_option maxHeartbeats 900000 in
theorem table_run (keyS : ProbComp P.KeyCoins) (ch : Lattice.Challenge P) :
    Compact.RunEq ((sampleMachine keyS ch).comp (Oracles.tables P)) (inline keyS ch) := by
  let p : Empty ⊕ Reg ≃ Empty := Equiv.equivOfIsEmpty _ _
  apply Compact.runEq_of_placed_steps _ _ p (tableView ch) (table_init keyS ch)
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
        simp only [inline,device,advance,tableView,retain,Coins.table_eq]
        rfl
    | inject i m =>
      rcases fin_two_cases i with rfl | rfl
      · erw [Machine.runFrom_map,run_tickQ Empty _ (d.write ch) T G ⟨F,H⟩ false {s with fromSender := some m},
          map_pure,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,PMF.pure_map]
        simp only [inline,device,advance,tableView,retain,Coins.table_eq]
        rfl
      · erw [map_pure,Machine.runFrom_pure,ProbOracleComp.simulate_pure,ProbOracleComp.runWith_pure,PMF.pure_map]
        rfl


/-- For every fixed challenge, the bounded-read controller backed by four
compressed oracles exactly reproduces the dense-table distinguisher. -/
theorem challenge_run (hpad : ∀ x : P.Pad, x+x=0) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (κ : ℕ) (ch : Lattice.Challenge P) :
    Compact.RunEq ((sampleMachine keyS ch).comp (Oracles.compressed P))
      (challengeMachine encS keyS κ ch) := by
  intro W Ref α _ _ _ Z ψ
  exact (compressed_run keyS ch Z ψ).trans <| (table_run keyS ch Z ψ).trans
    (inline_run hpad encS keyS κ ch Z ψ).symm

theorem challenge_trial (hpad : ∀ x : P.Pad, x+x=0) (encS : ProbComp P.EncCoins)
    (keyS : ProbComp P.KeyCoins) (κ : ℕ) {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (ψ : DeviceState (Wires.card W) Ref Unit) (law : ProbComp (Lattice.Challenge P)) :
    keyTrial encS keyS κ Z ψ law = ((law.eval.bind fun ch =>
      ((sampleMachine keyS ch).comp (Oracles.compressed P)).run Z ψ) true).toReal := by
  unfold keyTrial
  simp_rw [fun ch => (challenge_run hpad encS keyS κ ch Z ψ).symm]

end QromOT.BatchOT.FS.KeyMemory
