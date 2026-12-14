import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import QromOT.Security.FiatShamir.Passive.Coupling

/-! # Lifting the passive coupling to coherent oracle callers -/
noncomputable section
namespace QromOT.BatchOT.FS.PassiveExchange
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Passive (W0PState w0pNetC w0pInput W₀P)
open ReceiverExchange (RSpec4 OuterRep Reg place)
variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private def promote (X : Type) : Empty ⊕ X ↪ Reg ⊕ X :=
  Function.Embedding.sumMap Function.Embedding.inl (Function.Embedding.refl X)

set_option maxHeartbeats 1400000 in
private theorem step (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (q : SenderSim.RPort P) (s : Tape P × Progress P) :
    ((wrapped encS keyS).handle q).run (placeInner s) =
      Prod.map id placeInner <$> ProbOracleComp.simulate (wireMap (promote (SenderSim.RL P q)))
        (((common encS keyS κ).handle q).run s) := by
  obtain ⟨t,w⟩ := s
  rcases q with ⟨i,x⟩ | ⟨i,x⟩ | q
  · cases w with
    | fresh c m => rcases fin_two_cases i with rfl | rfl <;> cases x <;> cases c <;> cases m <;> rfl
    | active v =>
      rcases v with ⟨ph,c,m⟩
      rcases fin_two_cases i with rfl | rfl <;> cases x <;> cases ph <;> cases c <;> cases m <;> rfl
  · cases w <;> rcases fin_two_cases i with rfl | rfl <;> rfl
  · cases q with
    | read i | inject i _ =>
      cases w with
      | fresh c m => rcases fin_two_cases i with rfl | rfl <;> rfl
      | active v => rcases v with ⟨ph,c,m⟩; cases ph <;> rcases fin_two_cases i with rfl | rfl <;> rfl
    | main | bind | first | challenge =>
      cases w with
      | fresh c m => rfl
      | active v => rcases v with ⟨ph,c,m⟩; cases ph <;> rfl
    | deliver i =>
      let result := advance t i w.cursor
      let v := w.cursor
      let raw := (deliveryWith (M := StateM (W0PState P)) (fun j => w0pNetC (.deliver j)) i (ready t v)).run (innerState t v)
      have hi := innerDelivery t i v
      have hr := realDelivery t i v
      calc
        _ = pure (raw.1.1,(Cache.ready raw.1.2,raw.2)) := by
          cases w with
          | fresh c m => rcases fin_two_cases i with rfl | rfl <;> rfl
          | active v' =>
            rcases v' with ⟨ph,c,m⟩
            rcases fin_two_cases i with rfl | rfl <;> cases ph <;> rfl
        _ = pure (Sum.inr result.1,placeInner (t,.active result.2)) := by
          dsimp only [raw]
          rw [hi]
          rfl
        _ = _ := by
          rcases fin_two_cases i with rfl | rfl <;> dsimp at hr
          · change _ = pure (Sum.inr (senderStep (realState t v)).1,_)
            rw [hr]
            rfl
          · change _ = pure (Sum.inr (receiverStep true (realState t v)).1,_)
            rw [hr]
            rfl

theorem program {W α : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (Z : ProbOracleComp (QPorts W (SenderSim.RL P) (RSpec4 P)) α) (s : Tape P × Progress P) :
    (((wrapped encS keyS).host W).runFrom Z (placeInner s)) =
      Prod.map id placeInner <$> ProbOracleComp.simulate (wireMap (place W).toEmbedding)
        (((common encS keyS κ).host W).runFrom Z s) := by
  refine Machine.runFrom_simulate_self ((wrapped encS keyS).host W) ((common encS keyS κ).host W) placeInner (wireMap (place W).toEmbedding) ?_ Z s
  intro q t
  rcases q with op | ⟨p,e⟩
  · erw [QMachine.host_handle_inl,QMachine.host_handle_inl,ProbOracleComp.simulate_map,ProbOracleComp.simulate_query,Functor.map_map]
    rfl
  · erw [QMachine.host_handle_inr,QMachine.host_handle_inr,step encS keyS κ p t,
      ProbOracleComp.simulate_map,simulate_wireMap_wireMap,simulate_wireMap_wireMap]
    have eqEmb : (promote (SenderSim.RL P p)).trans (resolve e) = (resolve e).trans (place W).toEmbedding := by
      ext x
      rcases x with v | l
      · exact v.elim
      · rfl
    rw [eqEmb]
    rfl

private theorem initInner (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) :
    (wrapped encS keyS).init.eval = (common encS keyS κ).init.eval.map placeInner := by
  change _ = PMF.map (placeInner (P := P)) (_ : PMF (Tape P × Progress P))
  erw [ProbComp.eval_map,PMF.map_comp]
  exact innerInit encS keyS

/-- The scheduled adapter and the four-round real protocol are
identical for every quantum caller and reference system. -/
theorem wrappedRun {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (Z : ProbOracleComp (QPorts W (SenderSim.RL P) (RSpec4 P)) α) (ψ : DeviceState (Wires.card W) Ref Unit) :
    (wrapped encS keyS).run Z ψ = (real encS keyS κ).run Z ψ := by
  rw [← commonReal encS keyS κ Z ψ,QMachine.run_eq_bind,QMachine.run_eq_bind,initInner encS keyS κ]
  erw [PMF.bind_map]
  apply congrArg (fun k : Tape P × Progress P → PMF α => (common encS keyS κ).init.eval.bind k)
  funext s
  change (ProbOracleComp.runWith (closedHandler (W ⊕ Reg)) (Prod.fst <$> (((wrapped encS keyS).host W).runFrom Z (placeInner s))) (zeroExtend ψ (Wires.card Reg))).map Prod.fst = _
  erw [program encS keyS κ Z s,Functor.map_map,← ProbOracleComp.simulate_map]
  rw [← relabelState_zeroExtend (place W) (fun _ => rfl) ψ,runWith_closedHandler_wireMap_fst]
  rfl

/-- The real execution of the four-round protocol with both parties honest, as a
six-round execution with the same environment and the adapter in the adversary. -/
theorem realExecution {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W (Sum.elim (LP P) (L κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) Q R)) α) (ψ : DeviceState (Wires.card W) Ref Unit) :
    (qExecMachine (batchOT P encS keyS) (interactiveAdversary A) κ ∅).run Z ψ =
      (qExecMachine (protocol P encS keyS) A κ ∅).run Z ψ := by
  rw [QromOT.BatchOTq.Passive.exec_eq_W₀P P encS keyS κ (interactiveAdversary A) Z ψ]
  let B := (A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
  let M := (adapter (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
  change ((((A κ ∅).comp adapter).liftRight _ _).comp (W₀P P encS keyS)).run Z ψ = (B.comp (real encS keyS κ)).run Z ψ
  erw [QMachine.liftRight_comp (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)) (A κ ∅) adapter]
  refine (QMachine.run_comp_assoc B M (W₀P P encS keyS) Z ψ).trans ?_
  exact (QMachine.run_comp B (wrapped encS keyS) Z ψ).trans ((wrappedRun encS keyS κ _ _).trans
    (QMachine.run_comp B (real encS keyS κ) Z ψ).symm)

end QromOT.BatchOT.FS.PassiveExchange
