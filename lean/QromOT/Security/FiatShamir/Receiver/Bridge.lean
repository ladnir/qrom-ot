import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import QromOT.Security.FiatShamir.Receiver.Adapter
import QromOT.Security.FiatShamir.FSIdealFlat

/-! # Exact simulation of the four-round receiver interface by the interactive adapter -/
noncomputable section
namespace QromOT.BatchOT.FS.ReceiverExchange
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
variable {P : Params}

abbrev Joint (P : Params) := Local P × W0State P
abbrev Reg := Empty ⊕ (Empty ⊕ Empty)

def joint (s : State P) (last : Option (Flight P)) : Joint P :=
  (⟨s.H,s.fromReceiver⟩,⟨senderState s,s.T,s.bind,last⟩)

def afterMsg (s : State P) (m : Message P) : Option (Flight P) :=
  match m, s.sender, s.sentPayload with
  | .keys K,none,false => some (.f3 (seed s.H s.bind K (Sender.packet s.T s.s K)))
  | _,_,_ => some (encode m)

def afterPort (s : State P) (last : Option (Flight P)) : SenderSim.RPort P → Option (Flight P)
  | .inr (.inr (.inject i m)) => if i = 1 then afterMsg s m else last
  | .inr (.inr (.deliver i)) => if i = 0 then s.fromReceiver.elim last (afterMsg s) else last
  | _ => last

private def promote (X : Type) : Empty ⊕ X ↪ Reg ⊕ X :=
  Function.Embedding.sumMap Function.Embedding.inl (Function.Embedding.refl X)

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

def wrapped (encS : ProbComp P.EncCoins) :=
  ((adapter (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp (W₀ P encS)

set_option maxHeartbeats 500000 in
private theorem step (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (q : SenderSim.RPort P) (s : State P) (last : Option (Flight P)) :
    ((wrapped encS).handle q).run (joint s last) =
      (fun x => (x.1,joint x.2 (afterPort s last q))) <$>
        ProbOracleComp.simulate (wireMap (promote (SenderSim.RL P q)))
          ((((protocol P encS keyS κ {1}).routeCorrupt {1}).handle q).run s) := by
  rcases q with ⟨i,x⟩ | ⟨i,x⟩ | q
  · fin_cases i
    · obtain ⟨T,G,H,r,sc,c,p,rc,st,b,out,inbox⟩ := s
      cases x <;> cases p <;> rfl
    · rfl
  · fin_cases i <;> rfl
  cases q with
  | read i =>
    fin_cases i
    · obtain ⟨T,G,H,r,sc,c,p,rc,st,b,out,inbox⟩ := s
      cases out with
      | none => rfl
      | some m => cases m <;> rfl
    · rfl
  | inject i m =>
    fin_cases i
    · rfl
    · obtain ⟨T,G,H,r,sc,c,p,rc,st,b,out,inbox⟩ := s
      cases m <;> cases st <;> cases b <;> cases p <;> rfl
  | deliver i =>
    fin_cases i
    · obtain ⟨T,G,H,r,sc,c,p,rc,st,b,out,inbox⟩ := s
      cases inbox with
      | none => rfl
      | some m => cases m <;> cases st <;> cases b <;> cases p <;> rfl
    · rfl
  | main | bind | first | challenge => rfl


abbrev Ghost (P : Params) := State P × Option (Flight P)
abbrev RSpec4 (P : Params) := protocolSpec 2 (BatchInput P) (OTOutput P.Output)
  (RoutedNetQ 2 (BatchInput P) (Query P)) (OuterRep P)

def real (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) :=
  (protocol P encS keyS κ {1}).routeCorrupt {1}

/-- Record the last internal injection as auxiliary state. -/
def augmented (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (SenderSim.RL P) (RSpec4 P) where
  State := Ghost P
  init := (fun s => (s,none)) <$> (real encS keyS κ).init
  handle q := fun s => (fun x => (x.1,x.2,afterPort s.1 s.2 q)) <$> ((real encS keyS κ).handle q).run s.1

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
private theorem forgetInit {X Y : Type} (p : ProbComp X) (y : Y) :
    p.eval = (((fun x => (x,y)) <$> p).eval.map Prod.fst) := by
  rw [ProbComp.eval_map,PMF.map_comp]
  exact (PMF.map_id _).symm

theorem forget {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (Z : ProbOracleComp (QPorts W (SenderSim.RL P) (RSpec4 P)) α) (ψ : DeviceState (Wires.card W) Ref Unit) :
    (augmented encS keyS κ).run Z ψ = (real encS keyS κ).run Z ψ := by
  apply QMachine.run_eq_of_map _ _ (Prod.fst : Ghost P → State P)
  · exact forgetInit ((real encS keyS κ).init) (none : Option (Flight P))
  · intro q s
    dsimp only [augmented,StateT.run]
    erw [Functor.map_map]
    exact id_map _

def place (W : Type) : W ⊕ Empty ≃ W ⊕ Reg := Equiv.sumCongr (Equiv.refl W) (Equiv.equivOfIsEmpty _ _)
def jointOf (s : Ghost P) := joint s.1 s.2

private theorem jointCall (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (q : SenderSim.RPort P) (s : Ghost P) :
    ((wrapped encS).handle q).run (jointOf s) =
      Prod.map id jointOf <$> ProbOracleComp.simulate (wireMap (promote (SenderSim.RL P q)))
        (((augmented encS keyS κ).handle q).run s) := by
  erw [step encS keyS κ q s.1 s.2]
  dsimp only [augmented,StateT.run]
  erw [ProbOracleComp.simulate_map,Functor.map_map]
  rfl

theorem program {W α : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (Z : ProbOracleComp (QPorts W (SenderSim.RL P) (RSpec4 P)) α) (s : Ghost P) :
    (((wrapped encS).host W).runFrom Z (jointOf s)) =
      Prod.map id jointOf <$> ProbOracleComp.simulate (wireMap (place W).toEmbedding)
        (((augmented encS keyS κ).host W).runFrom Z s) := by
  refine Machine.runFrom_simulate_self ((wrapped encS).host W) ((augmented encS keyS κ).host W) jointOf (wireMap (place W).toEmbedding) ?_ Z s
  intro q t
  rcases q with op | ⟨p,e⟩
  · erw [QMachine.host_handle_inl,QMachine.host_handle_inl,ProbOracleComp.simulate_map,ProbOracleComp.simulate_query,Functor.map_map]
    rfl
  · erw [QMachine.host_handle_inr,QMachine.host_handle_inr,jointCall encS keyS κ p t,
      ProbOracleComp.simulate_map,simulate_wireMap_wireMap,simulate_wireMap_wireMap]
    have eqEmb : (promote (SenderSim.RL P p)).trans (resolve e) = (resolve e).trans (place W).toEmbedding := by
      ext x
      rcases x with v | l
      · exact v.elim
      · rfl
    rw [eqEmb]
    rfl

private theorem initJoint (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) :
    (wrapped encS).init.eval = (augmented encS keyS κ).init.eval.map jointOf := by
  simp only [wrapped,augmented,real,QMachine.comp,QMachine.liftRight,QMachine.routeCorrupt,
    protocol,adapter,W₀,RO.init,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,
    ProbComp.eval_map,PMF.bind_bind,PMF.pure_bind,PMF.map_bind,PMF.pure_map,
    jointOf,joint,senderState,SState.init,PMF.bind_const]
  conv_lhs => arg 2; ext T; arg 2; ext G; rw [PMF.bind_comm]; arg 2; ext F; rw [PMF.bind_comm]
  rfl

/-- The adapter above the interactive sender and the four-round real sender are
identical for every quantum caller and reference system. -/
theorem wrappedRun {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (Z : ProbOracleComp (QPorts W (SenderSim.RL P) (RSpec4 P)) α) (ψ : DeviceState (Wires.card W) Ref Unit) :
    (wrapped encS).run Z ψ = (real encS keyS κ).run Z ψ := by
  rw [← forget encS keyS κ Z ψ,QMachine.run_eq_bind,QMachine.run_eq_bind,initJoint encS keyS κ]
  erw [PMF.bind_map]
  apply congrArg (fun k : Ghost P → PMF α => (augmented encS keyS κ).init.eval.bind k)
  funext s
  change (ProbOracleComp.runWith (closedHandler (W ⊕ Reg)) (Prod.fst <$> (((wrapped encS).host W).runFrom Z (jointOf s))) (zeroExtend ψ (Wires.card Reg))).map Prod.fst = _
  erw [program encS keyS κ Z s,Functor.map_map,← ProbOracleComp.simulate_map]
  rw [← relabelState_zeroExtend (place W) (fun _ => rfl) ψ,runWith_closedHandler_wireMap_fst]
  rfl

/-- The real execution of the four-round protocol with corrupted receiver, as a
six-round execution with the same environment and the adapter in the adversary. -/
theorem realExecution {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W (Sum.elim (LP P) (L κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) Q R)) α) (ψ : DeviceState (Wires.card W) Ref Unit) :
    (qExecMachine (batchOT P encS keyS) (interactiveAdversary A) κ {1}).run Z ψ =
      (qExecMachine (protocol P encS keyS) A κ {1}).run Z ψ := by
  rw [exec_eq_W₀ P encS keyS κ (interactiveAdversary A) Z ψ]
  let B := (A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
  let M := (adapter (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
  change ((((A κ {1}).comp adapter).liftRight _ _).comp (W₀ P encS)).run Z ψ = (B.comp (real encS keyS κ)).run Z ψ
  erw [QMachine.liftRight_comp (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)) (A κ {1}) adapter]
  refine (QMachine.run_comp_assoc B M (W₀ P encS) Z ψ).trans ?_
  exact (QMachine.run_comp B (wrapped encS) Z ψ).trans ((wrappedRun encS keyS κ _ _).trans
    (QMachine.run_comp B (real encS keyS κ) Z ψ).symm)

end QromOT.BatchOT.FS.ReceiverExchange
