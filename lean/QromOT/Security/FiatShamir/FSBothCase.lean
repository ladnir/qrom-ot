import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import QromOT.Security.FiatShamir.Passive.Cases

/-! # Both parties corrupt: exact simulation of the mailbox and the four coherent ports -/
noncomputable section
namespace QromOT.BatchOT.FS.Both
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open ReceiverExchange (OuterRep RSpec4)
open QromOT.BatchOTq.Receiver.Sim (FLend FSpec)
variable {P : Params}

structure Local (P : Params) where
  T : P.Table
  bind : P.BindTable
  H : Hashes P
  fromSender : Option (Message P) := none
  fromReceiver : Option (Message P) := none

private def gateB {n m : ℕ} (f : (Fin n → Bool) → Fin m → Bool) (s : Local P) :
    ProbOracleComp (QPorts (Empty ⊕ Fin (n+m)) (FLend P) (FSpec P)) (OuterRep P × Local P) := do
  let _ ← ProbOracleComp.query (.inl ⟨n+m,Function.Embedding.inr,.unitary (xorGate f)⟩)
  return (.inr none,s)

def net : (q : Query P) → Local P →
    ProbOracleComp (QPorts (Empty ⊕ lend P q) (FLend P) (FSpec P)) (OuterRep P × Local P)
  | .deliver _,s => pure (.inr none,s)
  | .inject i m,s => pure (.inr none,if i = 0 then {s with fromSender := some m} else {s with fromReceiver := some m})
  | .read i,s => pure (.inr (if i = 0 then s.fromSender else s.fromReceiver),s)
  | .main,s => gateB (mainFun P s.T) s
  | .bind,s => gateB (bindFun P s.bind) s
  | .first,s => gateB (onBits (fun K => bitVecEquiv P.wb (s.H.first K))) s
  | .challenge,s => gateB (onBits (fun d : Digests P => code P.Seed (s.H.challenge d))) s

variable [Nonempty P.Table] [Nonempty P.Seed]
def machine : FS.Simulator P Empty where
  State := Local P
  init := do
    let (T,G) ← RO.init P
    let F ← ProbComp.uniform (P.Flight1 → BitVec P.wb)
    let C ← ProbComp.uniform (Digests P → P.Seed)
    return ⟨T,G,⟨F,C⟩,none,none⟩
  handle
    | .inl _ => fun s => pure (.inl none,s)
    | .inr q => net q

def joint (κ : ℕ) := ((machine (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
  ((BatchOTq.Passive.SimP.FqB P κ).routeCorrupt Finset.univ)

def project (s : State P) : Local P × BatchState P := (⟨s.T,s.bind,s.H,s.fromSender,s.fromReceiver⟩,{})

abbrev Reg := Empty ⊕ Empty
def place (W : Type) : W ⊕ Empty ≃ W ⊕ Reg := Equiv.sumCongr (Equiv.refl W) (Equiv.equivOfIsEmpty _ _)
private def promote (X : Type) : Empty ⊕ X ↪ Reg ⊕ X :=
  Function.Embedding.sumMap Function.Embedding.inl (Function.Embedding.refl X)

variable [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
def real (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) :=
  (protocol P encS keyS κ Finset.univ).routeCorrupt Finset.univ

private theorem step (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (q : SenderSim.RPort P) (s : State P) :
    ((joint (P := P) κ).handle q).run (project s) =
      Prod.map id project <$> ProbOracleComp.simulate (wireMap (promote (SenderSim.RL P q)))
        (((real encS keyS κ).handle q).run s) := by
  rcases q with ⟨i,x⟩ | ⟨i,x⟩ | q
  · rcases fin_two_cases i with rfl | rfl <;> rfl
  · rcases fin_two_cases i with rfl | rfl <;> rfl
  · cases q with
    | deliver i | inject i _ => rcases fin_two_cases i with rfl | rfl <;> rfl
    | read _ | main | bind | first | challenge => rfl

theorem program {W α : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (Z : ProbOracleComp (QPorts W (SenderSim.RL P) (RSpec4 P)) α) (s : State P) :
    (((joint (P := P) κ).host W).runFrom Z (project s)) =
      Prod.map id project <$> ProbOracleComp.simulate (wireMap (place W).toEmbedding)
        (((real encS keyS κ).host W).runFrom Z s) := by
  refine Machine.runFrom_simulate_self ((joint (P := P) κ).host W) ((real encS keyS κ).host W) project (wireMap (place W).toEmbedding) ?_ Z s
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
    (joint (P := P) κ).init.eval = (real encS keyS κ).init.eval.map project := by
  simp only [joint,real,BatchOTq.Passive.SimP.FqB,QMachine.comp,QMachine.liftRight,QMachine.routeCorrupt,
    protocol,machine,RO.init,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,PMF.map_bind,PMF.pure_map,
    project,PMF.bind_bind,PMF.pure_bind,PMF.bind_const]
  erw [show ((BatchOTq.Passive.SimP.FqB P κ).init.eval) = PMF.pure ({} : BatchState P) from ProbComp.eval_pure _,PMF.pure_bind]
  rfl

/-- The both-corrupt ideal and four-round real machines are
identical for every quantum caller and reference system. -/
theorem wrappedRun {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (Z : ProbOracleComp (QPorts W (SenderSim.RL P) (RSpec4 P)) α) (ψ : DeviceState (Wires.card W) Ref Unit) :
    (joint (P := P) κ).run Z ψ = (real encS keyS κ).run Z ψ := by
  rw [QMachine.run_eq_bind,QMachine.run_eq_bind,initInner encS keyS κ]
  erw [PMF.bind_map]
  apply congrArg (fun k : State P → PMF α => (real encS keyS κ).init.eval.bind k)
  funext s
  change (ProbOracleComp.runWith (closedHandler (W ⊕ Reg)) (Prod.fst <$> (((joint (P := P) κ).host W).runFrom Z (project s))) (zeroExtend ψ (Wires.card Reg))).map Prod.fst = _
  erw [program encS keyS κ Z s,Functor.map_map,← ProbOracleComp.simulate_map]
  rw [← relabelState_zeroExtend (place W) (fun _ => rfl) ψ,runWith_closedHandler_wireMap_fst]
  rfl

def adversary {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L) :
    BatchOTq.IdealAdv P Q R L where
  Reg κ := A.Reg κ ⊕ Empty
  machine κ C := (A κ C).comp machine

theorem exactExecution {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W (Sum.elim (LP P) (L κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) Q R)) α) (ψ : DeviceState (Wires.card W) Ref Unit) :
    (qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
      (adversary A) κ Finset.univ).run Z ψ = (qExecMachine (protocol P encS keyS) A κ Finset.univ).run Z ψ := by
  simp only [qExecMachine,adversary]
  rw [QMachine.liftRight_comp]
  let B := (A κ Finset.univ).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
  let M := (machine (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
  refine (QMachine.run_comp_assoc B M ((BatchOTq.Passive.SimP.FqB P κ).routeCorrupt Finset.univ) Z ψ).trans ?_
  exact (QMachine.run_comp B (joint κ) Z ψ).trans ((wrappedRun encS keyS κ _ _).trans
    (QMachine.run_comp B (real encS keyS κ) Z ψ).symm)

end QromOT.BatchOT.FS.Both
