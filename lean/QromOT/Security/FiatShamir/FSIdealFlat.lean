import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import QromOT.Security.FiatShamir.Receiver.Tail

/-! # The four-round ideal execution on the protocol's native ports

The joint state contains the simulator's private state and the batch functionality's
state. The environment and adversary see the same classical replies and four
coherent oracles through CSLib's corruption routing. -/
noncomputable section
namespace QromOT.BatchOT.FS.SenderSim
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
variable {P : Params}
abbrev Joint (P : Params) := Private P × BatchState P

def pollParty (i : Fin 2) (x : BatchInput P) (s : Joint P) : Option (OTOutput P.Output) × Joint P :=
  if i = 0 then (none,s) else
    let a := inputStep i x s.2
    (a.1,(s.1,a.2))

def deliverStep [Nonempty P.OutSeed] (cfg : SimConfig P) (s : Joint P) :
    ProbComp (Option (Message P) × Joint P) :=
  match s.1.phase,s.1.fromSender with
  | .start,_ => pure ((keyReply s.1).1, ( (keyReply s.1).2,s.2))
  | _,some m => Equiv.prodAssoc _ _ _ <$> evalRecv cfg s.1 s.2 m
  | _,none => pure (none,s)

private def flatGate {n m : ℕ} (f : (Fin n → Bool) → Fin m → Bool) (s : Joint P) :
    ProbOracleComp (QPorts (Empty ⊕ Fin (n+m)) (fun _ : Empty => Empty) OracleSpec.empty)
      (Option (Message P) × Joint P) := do
  let _ ← ProbOracleComp.query (.inl ⟨n+m,Function.Embedding.inr,.unitary (xorGate f)⟩)
  return (none,s)

def flatNet [Nonempty P.OutSeed] (cfg : SimConfig P) : (q : Query P) → Joint P →
    ProbOracleComp (QPorts (Empty ⊕ lend P q) (fun _ : Empty => Empty) OracleSpec.empty)
      (Option (Message P) × Joint P)
  | .deliver i,s => if i = 1 then ProbOracleComp.sample (deliverStep cfg s) else pure (none,s)
  | .inject i m,s => if i = 0 then
      ProbOracleComp.sample (Equiv.prodAssoc _ _ _ <$> evalRecv cfg {s.1 with fromSender := some m} s.2 m)
    else pure (none,s)
  | .read i,s => pure (if i = 0 then s.1.fromSender else s.1.fromReceiver,s)
  | .main,s => flatGate (mainFun P s.1.T) s
  | .bind,s => flatGate (bindFun P s.1.G) s
  | .first,s => flatGate (onBits (fun K => bitVecEquiv P.wb (s.1.H.first K))) s
  | .challenge,s => flatGate (onBits (fun a : Digests P => code P.Seed (s.1.H.challenge a))) s

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
def flat (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (CutLend P) (CutReply P) where
  State := Joint P
  init := (fun s => (s,{})) <$> init keyS
  handle
    | .inl (i,x) => fun s => pure (pollParty i x s)
    | .inr q => flatNet cfg q

private def inc (X : Type) : Empty ⊕ X ↪ (Empty ⊕ Empty) ⊕ X :=
  Function.Embedding.sumMap Function.Embedding.inl (Function.Embedding.refl X)

abbrev RPort (P : Params) := (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (Query P)
abbrev RL (P : Params) : RPort P → Type := Sum.elim (LP P) (CutLend P)

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
private theorem route_sample {V W : Type} (e : V ↪ W) (X : ProbComp ((Option (Message P) × Private P) × BatchState P)) :
    Equiv.prodAssoc _ _ _ <$> ProbOracleComp.sample (spec := ClosedPorts W)
      (Prod.map (Prod.map (Sum.inr (α := Option (OTOutput P.Output))) id) id <$> X) =
    ProbOracleComp.simulate (wireMap e)
      (do let (a,t) ← ProbOracleComp.sample (spec := ClosedPorts V) (Equiv.prodAssoc _ _ _ <$> X)
          return (Sum.inr (α := Option (OTOutput P.Output)) a,t)) := by
  simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_pure,ProbOracleComp.simulate_sample,ProbOracleComp.sample_map,Functor.map_map,bind_map_left]
  rw [← bind_pure_comp]
  rfl

private theorem flat_call (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    (q : RPort P) (st : Joint P) :
    ((idealMachine keyS cfg κ).handle q).run st =
      ProbOracleComp.simulate (wireMap (inc (RL P q))) ((((flat keyS cfg).routeCorrupt {0}).handle q).run st) := by
  rcases st with ⟨s,F⟩
  rcases q with ⟨i,x⟩ | ⟨i,x⟩ | q
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  cases q with
  | read i => rfl
  | main | bind | first | challenge => rfl
  | inject i m =>
    fin_cases i
    · erw [ideal_inject]
      exact route_sample (inc Empty) (evalRecv cfg {s with fromSender := some m} F m)
    · rfl
  | deliver i =>
    fin_cases i
    · rfl
    · erw [ideal_deliver]
      rcases s with ⟨T,G,H,K,k,ph,packet,reply⟩
      cases ph <;> cases packet <;> try rfl
      all_goals exact route_sample (P := P) (inc Empty) (evalRecv cfg _ F _)

/-- The two empty private registers of the closed ideal execution have exactly
the same physical wires as the single empty register in the joint description. -/
def placement (W : Type) : W ⊕ Empty ≃ W ⊕ (Empty ⊕ Empty) :=
  Equiv.sumCongr (Equiv.refl W) (Equiv.equivOfIsEmpty _ _)

private theorem keep_id {m : Type → Type} [Functor m] [LawfulFunctor m] {A B : Type} (x : m (A × B)) :
    Prod.map id id <$> x = x := by simp

theorem flat_program {W α : Type} (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    (s : Joint P) (Z : ProbOracleComp (QPorts W (RL P) (protocolSpec 2 (BatchInput P) (OTOutput P.Output)
      (RoutedNetQ 2 (BatchInput P) (Query P)) (RoutedNetR (OTOutput P.Output) (Option (Message P))))) α) :
    ((idealMachine keyS cfg κ).host W).runFrom Z s = ProbOracleComp.simulate (wireMap (placement W).toEmbedding)
      ((((flat keyS cfg).routeCorrupt {0}).host W).runFrom Z s) := by
  let A := (idealMachine keyS cfg κ).host W
  let B := ((flat keyS cfg).routeCorrupt {0}).host W
  have h (q) (t : Joint P) : (A.handle q).run t = Prod.map id (id : Joint P → Joint P) <$>
      ProbOracleComp.simulate (wireMap (placement W).toEmbedding) ((B.handle q).run t) := by
    erw [keep_id]
    rcases q with op | ⟨p,e⟩
    · erw [QMachine.host_handle_inl,QMachine.host_handle_inl,ProbOracleComp.simulate_map,ProbOracleComp.simulate_query]
      rfl
    · erw [QMachine.host_handle_inr,QMachine.host_handle_inr,flat_call,
        simulate_wireMap_wireMap,simulate_wireMap_wireMap]
      apply congrArg (fun h => ProbOracleComp.simulate (wireMap h) _)
      ext x
      rcases x with v | l
      · exact v.elim
      · rfl
  have hrun := Machine.runFrom_simulate_self A B (id : Joint P → Joint P)
    (wireMap (placement W).toEmbedding) h Z s
  erw [keep_id] at hrun
  exact hrun

theorem flat_run {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    (Z : ProbOracleComp (QPorts W (RL P) (protocolSpec 2 (BatchInput P) (OTOutput P.Output)
      (RoutedNetQ 2 (BatchInput P) (Query P)) (RoutedNetR (OTOutput P.Output) (Option (Message P))))) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (idealMachine keyS cfg κ).run Z ρ = ((flat keyS cfg).routeCorrupt {0}).run Z ρ := by
  rw [QMachine.run_eq_bind,QMachine.run_eq_bind]
  have init_eq : (idealMachine keyS cfg κ).init.eval = ((flat keyS cfg).routeCorrupt {0}).init.eval := by
    change ((pure ({} : BatchState P) >>= fun F => init keyS >>= fun s => pure (s,F) : ProbComp (Joint P)).eval) =
      (((fun (s : Private P) => (s,({} : BatchState P))) <$> init (P := P) keyS).eval)
    simp only [pure_bind,ProbComp.eval_bind,ProbComp.eval_pure]
    rw [ProbComp.eval_map,← PMF.bind_pure_comp]
    rfl
  rw [init_eq]
  refine congrArg (fun k : Joint P → PMF α => ((flat keyS cfg).routeCorrupt {0}).init.eval.bind k) ?_
  funext s
  erw [flat_program,← ProbOracleComp.simulate_map]
  rw [← relabelState_zeroExtend (placement W) (fun _ => rfl) ρ,runWith_closedHandler_wireMap_fst]
  rfl

/-- The complete ideal execution against any real adversary and native quantum
environment equals the routed joint description. No restriction on call order. -/
theorem flat_execution {Q R : Type} {L : ℕ → Q → Type} (A : RealAdv P Q R L)
    (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    {W Ref β : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W (Sum.elim (LP P) (L κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) Q R)) β)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (adversary A keyS cfg) κ {0}).run Z ρ =
      (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        ((flat keyS cfg).routeCorrupt {0})).run Z ρ := by
  rw [execution A keyS cfg κ Z ρ]
  rw [QMachine.run_comp,QMachine.run_comp]
  apply flat_run

end QromOT.BatchOT.FS.SenderSim
