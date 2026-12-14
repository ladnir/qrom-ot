import QromOT.Security.FiatShamir.Key.Ports

/-! # Four-round key reduction with a finite first-flight write -/
noncomputable section
namespace QromOT.BatchOT.FS.KeyMemory
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Quantum.CompressedOracle
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum RoutedOracle
open CorruptSender CorruptSender.Proofs
variable {P : Params}

/-- Coins used by the receiver inside the public-key test. The unselected
public key and the common setup row come from its external challenge. -/
structure Coins (P : Params) where
  b : P.Row → ZMod 2
  kc : P.Row → P.KeyCoins
  n : FirstNonce P
  ρ : P.Seed
  ab : P.OutSeed

def Coins.write (d : Coins P) (ch : Lattice.Challenge P) : Write P :=
  Compact.activeWrite d.n d.b (fun ia => d.kc ia.1) ch

def Coins.initial (d : Coins P) : Memory P :=
  {coins := nonceCoins d.b d.kc d.n d.ρ d.ab, keys := firstFlight d.n}

def Coins.table (d : Coins P) (ch : Lattice.Challenge P) (T₀ : P.Table) : P.Table :=
  let T := withSetup T₀ (fun i => (ch i).1)
  programFirst T (firstFlight d.n) (firstPads d.n) (FirstFlight.keysOf d.b d.kc T (fun i => (ch i).2))

theorem Coins.table_eq (d : Coins P) (ch : Lattice.Challenge P) (T₀ : P.Table) :
    d.table ch T₀ = fun x => (d.write ch x).getD (T₀ x) := by
  change programFirst (withSetup T₀ (fun i => (ch i).1)) (firstFlight d.n) (firstPads d.n)
    (fun i a => if a = d.b i then P.pubKey (ch i).1 (d.kc i) else (ch i).2) = _
  rw [Compact.programFirst_eq_patch,Compact.withSetup_eq_patch]
  funext x
  dsimp only [Coins.write,Compact.activeWrite]
  cases Compact.firstWrite (firstFlight d.n) (firstPads d.n) _ x <;> rfl

theorem Coins.project_init (hpad : ∀ x : P.Pad, x+x=0) (d : Coins P) (ch : Lattice.Challenge P)
    (T₀ : P.Table) (G : P.BindTable) (H : Hashes P) (sc : SendCoins P) :
    project ({T := d.table ch T₀,bind := G,H,r := nonceCoins d.b d.kc d.n d.ρ d.ab,s := sc} : State P) =
      d.initial := by
  dsimp only [project,Coins.table,Coins.initial]
  rw [nonceFirst hpad]

def partyCall (i : Fin 2) (x : BatchInput P) (s : Memory P) : Option (OTOutput P.Output) × Memory P :=
  if i = 0 then (none,s) else
  match x with
  | .send _ => (none,s)
  | .choose σ => if s.choice.isNone then (none,{s with choice := some σ}) else (none,s)
  | .query => match s.phase with
    | .done o => (some o,s)
    | _ => (none,s)

theorem partyCall_eq (i : Fin 2) (x : BatchInput P) (s : State P) :
    partyCall i x (project s) = Prod.map id project (party {0} i x s) := by
  rcases fin_two_cases i with rfl | rfl
  · rfl
  · cases x with
    | send => rfl
    | choose σ => cases hc : s.choice <;> simp [partyCall,party,project,hc]
    | query => cases hp : s.receiver <;> simp [partyCall,party,project,hp]

variable [Nonempty P.Table]

def net (w : Write P) : (q : Query P) → Memory P →
    ProbOracleComp (FourPorts P (Empty ⊕ lend P q)) (Option (Message P) × Memory P)
  | .read i,s => pure (if i = 0 then s.fromSender else s.fromReceiver,s)
  | .deliver i,s => if i = 0 then pure (none,s) else tickQ w true s
  | .inject i m,s => if i = 0 then tickQ w false {s with fromSender := some m} else pure (none,s)
  | .main,s => do
    let _ ← core w (.inr ⟨.mainQuery,Function.Embedding.inr⟩)
    return (none,s)
  | .bind,s => do
    let _ ← core w (.inr ⟨.bindQuery,Function.Embedding.inr⟩)
    return (none,s)
  | .first,s => do
    let _ ← ProbOracleComp.query (spec := FourPorts P _) (.inr ⟨.inr (.inl (.query (fun _ => false))),Function.Embedding.inr⟩)
    return (none,s)
  | .challenge,s => do
    let _ ← ProbOracleComp.query (spec := FourPorts P _) (.inr ⟨.inr (.inr (.query (fun _ => false))),Function.Embedding.inr⟩)
    return (none,s)

/-- The key test has access to the same party and network ports as the real
protocol. Its four oracle tables are supplied through imports. -/
def machine (d : Coins P) (ch : Lattice.Challenge P) :
    QMachine Empty (FourL P) (FourR P) (CutLend P) (CutReply P) where
  State := Memory P
  init := pure d.initial
  handle
    | .inl (i,x) => fun s => pure (partyCall i x s)
    | .inr q => net (d.write ch) q

def Coins.sample [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins) : ProbComp (Coins P) := do
  let b ← ProbComp.uniform (P.Row → ZMod 2)
  let kc ← samplePi keyS
  let n ← ProbComp.uniform (FirstNonce P)
  let ρ ← ProbComp.uniform P.Seed
  let ab ← ProbComp.uniform P.OutSeed
  return ⟨b,kc,n,ρ,ab⟩

/-- The distribution at the key-game boundary can be sampled with finite receiver
coins independent of all four oracle tables. Sender coins disappear upon projection. -/
theorem initialLaw [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty P.Salt] [Nonempty P.Offset]
    [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}] (hpad : ∀ x : P.Pad, x+x=0)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (ch : Lattice.Challenge P) :
    (challengeSampler encS keyS ch).eval.map (fun s => ((s.T,s.bind),s.H,project s)) =
      (Coins.sample keyS).eval.bind fun d => ((Oracles.tables P).init.eval.map fun st =>
        ((d.table ch st.1.1,st.1.2),(⟨st.2.1,st.2.2⟩ : Hashes P),d.initial)) := by
  simp only [challengeSampler,Coins.sample,Oracles.tables,Oracles.twoTables,Compact.Parallel.pair,
    ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,PMF.map_bind,PMF.pure_map,
    PMF.bind_bind,PMF.pure_bind]
  conv_lhs => arg 2; ext G; arg 2; ext F; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext G; arg 2; ext F; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext kc; arg 2; ext G; arg 2; ext F; arg 2; ext H; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext kc; arg 2; ext G; arg 2; ext F; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext kc; arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext kc; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext kc; arg 2; ext n; arg 2; ext G; arg 2; ext F; arg 2; ext H; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext kc; arg 2; ext n; arg 2; ext G; arg 2; ext F; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext kc; arg 2; ext n; arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext kc; arg 2; ext n; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext kc; arg 2; ext n; arg 2; ext rho; arg 2; ext G; arg 2; ext F; arg 2; ext H; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext kc; arg 2; ext n; arg 2; ext rho; arg 2; ext G; arg 2; ext F; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext kc; arg 2; ext n; arg 2; ext rho; arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext kc; arg 2; ext n; arg 2; ext rho; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext kc; arg 2; ext n; arg 2; ext rho; arg 2; ext ab; arg 2; ext G; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext kc; arg 2; ext n; arg 2; ext rho; arg 2; ext ab; rw [PMF.bind_comm]
  conv_lhs => arg 2; ext b; arg 2; ext kc; arg 2; ext n; arg 2; ext rho; arg 2; ext ab; arg 2; ext H; rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext b
  apply congrArg (PMF.bind _)
  funext kc
  apply congrArg (PMF.bind _)
  funext n
  apply congrArg (PMF.bind _)
  funext rho
  apply congrArg (PMF.bind _)
  funext ab
  apply congrArg (PMF.bind _)
  funext H
  apply congrArg (PMF.bind _)
  funext F
  apply congrArg (PMF.bind _)
  funext G
  apply congrArg (PMF.bind _)
  funext T
  let d : Coins P := ⟨b,kc,n,rho,ab⟩
  change ((sendCoinsS P encS).eval.bind fun sc => PMF.pure
    ((d.table ch T,G),(⟨F,H⟩ : Hashes P),project
      ({T := d.table ch T,bind := G,H := ⟨F,H⟩,r := nonceCoins d.b d.kc d.n d.ρ d.ab,s := sc} : State P))) = _
  simp only [Coins.project_init hpad,PMF.bind_const]
  rfl

open OracleComp (IsQueryBounded IsCostBounded)

theorem machine_bound (d : Coins P) (ch : Lattice.Challenge P) :
    (machine d ch).IsBounded (2 + 2 * Compact.ActiveReduction.reads P) := by
  refine ⟨.pure _ _, ?_⟩
  rintro (⟨i,x⟩ | q) s
  · exact .pure _ _
  · cases q with
    | read => exact .pure _ _
    | deliver i =>
      rcases fin_two_cases i with rfl | rfl <;> first | exact .pure _ _ | exact tickQ_bound (P := P) _ _ _
    | inject i m =>
      rcases fin_two_cases i with rfl | rfl <;> first | exact .pure _ _ | exact tickQ_bound (P := P) _ _ _
    | main =>
      apply IsCostBounded.mono (n := 2) _ (by omega)
      change IsQueryBounded ((core (V := Empty ⊕ lend P .main) (d.write ch) (.inr ⟨.mainQuery,Function.Embedding.inr⟩)) >>= _) 2
      apply IsCostBounded.bind (m := 0) (n := 2)
      · unfold core
        exact (IsCostBounded.query _).bind (m := 1) fun _ => IsCostBounded.query _
      · intro
        exact .pure _ _
    | bind | first | challenge =>
      exact ((IsCostBounded.query _).bind (m := 0) fun _ => IsCostBounded.pure _ _).mono (by omega)


def sampleMachine [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins)
    (ch : Lattice.Challenge P) :
    QMachine Empty (FourL P) (FourR P) (CutLend P) (CutReply P) where
  State := Coins P × Memory P
  init := (fun d => (d,d.initial)) <$> Coins.sample keyS
  handle q := fun (d,s) => (fun r => (r.1,d,r.2)) <$> ((machine d ch).handle q).run s

theorem sampleMachine_bound [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins)
    {ck : ℕ} (hk : IsQueryBounded keyS ck) (ch : Lattice.Challenge P) :
    (sampleMachine keyS ch).IsBounded
      (max (Fintype.card P.Row * ck + 4) (2 + 2 * Compact.ActiveReduction.reads P)) := by
  refine ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr ?_, ?_⟩
  · apply IsCostBounded.mono _ (Nat.le_max_left _ _)
    exact ((uniform_isQueryBounded _).bind fun _ => (samplePi_isQueryBounded hk).bind fun _ =>
      (uniform_isQueryBounded _).bind fun _ => (uniform_isQueryBounded _).bind fun _ =>
        (uniform_isQueryBounded _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega)
  · rintro q ⟨d,s⟩
    apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
    exact ((machine_bound d ch).2 q s).mono (Nat.le_max_right _ _)

theorem compressed_run [Nonempty P.Seed] [Nonempty P.OutSeed] (keyS : ProbComp P.KeyCoins)
    (ch : Lattice.Challenge P) :
    Compact.RunEq ((sampleMachine keyS ch).comp (Oracles.compressed P))
      ((sampleMachine keyS ch).comp (Oracles.tables P)) := by
  intro W Ref α _ _ _ Z ψ
  let K := sampleMachine keyS ch
  exact (QMachine.run_comp K (Oracles.compressed P) Z ψ).trans <|
    (Oracles.four_run P _ _).trans (QMachine.run_comp K (Oracles.tables P) Z ψ).symm

end QromOT.BatchOT.FS.KeyMemory
