import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import QromOT.Security.FiatShamir.Sender.Bound

/-! # Corrupt-sender routing for the four-round batch protocol

Translate the adversary's host program to the same native ports used in the
adaptive Fiat–Shamir bound. The translation applies to either world and retains
the original caller's wires. -/
noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
variable {P : Params}

abbrev RoutedReply (P : Params) := protocolSpec 2 (BatchInput P) (OTOutput P.Output)
  (RoutedNetQ 2 (BatchInput P) (Query P)) (RoutedNetR (OTOutput P.Output) (Option (Message P)))

def senderCall {W : Type} :
    (q : QOp W ⊕ (Σ p : SenderSim.RPort P, SenderSim.RL P p ↪ W)) →
      ProbOracleComp (QPorts W (CutLend P) (CutReply P)) (QPorts W (SenderSim.RL P) (RoutedReply P) q)
  | .inl op => ProbOracleComp.query (spec := QPorts W (CutLend P) (CutReply P)) (.inl op)
  | .inr ⟨.inl (i,x), e⟩ => if i = 0 then pure none else ProbOracleComp.query (spec := QPorts W (CutLend P) (CutReply P)) (.inr ⟨.inl (i,x),e⟩)
  | .inr ⟨.inr (.inl (i,x)),e⟩ => if i = 0 then Sum.inl <$> ProbOracleComp.query
      (spec := QPorts W (CutLend P) (CutReply P)) (.inr ⟨.inl (i,x),e⟩) else pure (.inl none)
  | .inr ⟨.inr (.inr q),e⟩ => Sum.inr <$> ProbOracleComp.query
      (spec := QPorts W (CutLend P) (CutReply P)) (.inr ⟨.inr q,e⟩)

private theorem runMap {ι σ α β : Type} {spec : ι → Type} (f : α → β)
    (x : StateT σ (ProbOracleComp spec) α) (s : σ) :
    (f <$> x).run s = (fun p => (f p.1, p.2)) <$> x.run s := StateT.run_map f x s

theorem senderProgram {W α : Type}
    (M : QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (CutLend P) (CutReply P))
    (Z : ProbOracleComp (QPorts W (SenderSim.RL P) (RoutedReply P)) α) (s : M.State) :
    (((M.routeCorrupt {0}).host W).runFrom Z s) =
      (M.host W).runFrom (ProbOracleComp.simulate senderCall Z) s := by
  have h := Machine.runFrom_simulate_left (M.host W) ((M.routeCorrupt {0}).host W) id
    senderCall (fun i => ProbOracleComp.query i) (fun q t => ?_) Z s
  · erw [ProbOracleComp.simulate_query_self, Prod.map_id, id_map] at h
    exact h.symm
  · erw [ProbOracleComp.simulate_query_self, Prod.map_id, id_map]
    rcases q with op | ⟨(⟨i,x⟩ | ⟨i,x⟩ | q),e⟩
    · exact Machine.runFrom_query _ _ _
    · by_cases h : i = 0
      · simp only [senderCall,h,↓reduceIte]
        erw [QMachine.host_handle_inr,QMachine.routeCorrupt_handle_inl_of_mem _ _ (by simpa using h)]
        rfl
      · simp only [senderCall,h,↓reduceIte]
        erw [Machine.runFrom_query,QMachine.host_handle_inr,QMachine.host_handle_inr,QMachine.routeCorrupt_handle_inl_of_notMem _ _ (by simpa using h)]
        rfl
    · by_cases h : i = 0
      · simp only [senderCall,h,↓reduceIte]
        erw [Machine.runFrom_map,Machine.runFrom_query,QMachine.host_handle_inr,QMachine.host_handle_inr,QMachine.routeCorrupt_handle_inr_inl_of_mem _ _ (by simpa using h),
          runMap,ProbOracleComp.simulate_map]
        rfl
      · simp only [senderCall,h,↓reduceIte]
        erw [QMachine.host_handle_inr,QMachine.routeCorrupt_handle_inr_inl_of_notMem _ _ (by simpa using h)]
        rfl
    · simp only [senderCall]
      erw [Machine.runFrom_map,Machine.runFrom_query,QMachine.host_handle_inr,QMachine.host_handle_inr,QMachine.routeCorrupt_handle_inr_inr,
        runMap,ProbOracleComp.simulate_map]
      rfl

theorem senderRun {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (M : QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (CutLend P) (CutReply P))
    (Z : ProbOracleComp (QPorts W (SenderSim.RL P) (RoutedReply P)) α)
    (ψ : DeviceState (Wires.card W) Ref Unit) :
    (M.routeCorrupt {0}).run Z ψ = M.run (ProbOracleComp.simulate senderCall Z) ψ := by
  rw [QMachine.run_eq_bind,QMachine.run_eq_bind]
  congr 1
  funext s
  erw [senderProgram M Z s]
  rfl


def routedBindCost : SenderSim.RPort P → ℕ
  | .inr (.inr q) => bindCost (.inr q)
  | _ => 0

private def portCharge {W : Type} {ι : Type} {L : ι → Type} (c : ι → ℕ) :
    QOp W ⊕ (Σ q, L q ↪ W) → ℕ
  | .inl _ => 0
  | .inr ⟨q,_⟩ => c q

theorem senderCost {W α : Type} (Z : ProbOracleComp (QPorts W (SenderSim.RL P) (RoutedReply P)) α)
    {q : ℕ} (h : OracleComp.IsCostBounded (portCost routedBindCost) Z q) :
    OracleComp.IsCostBounded (portCost bindCost) (ProbOracleComp.simulate senderCall Z) q := by
  have eqCost {ι : Type} {L : ι → Type} (c : ι → ℕ) : portCost (WZ := W) (LE := L) c =
      Sum.elim (fun _ => 0) (portCharge c) := by funext x; rcases x with j | op | p <;> rfl
  rw [eqCost] at h ⊢
  refine ProbOracleComp.isCostBounded_simulate (fun x => ?_) h
  rcases x with op | ⟨(⟨i,x⟩ | ⟨i,x⟩ | x),e⟩
  · exact OracleComp.IsCostBounded.query _
  · by_cases hi : i = 0 <;> simp only [senderCall,hi,↓reduceIte]
    · exact OracleComp.IsCostBounded.pure _ _
    · exact OracleComp.IsCostBounded.query _
  · by_cases hi : i = 0 <;> simp only [senderCall,hi,↓reduceIte]
    · exact (OracleComp.isCostBounded_map_iff _ _ _).2 (.query _)
    · exact OracleComp.IsCostBounded.pure _ _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).2 (.query _)



variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]
    [Nonempty P.RowPub]

/-- Given the vector challenge, run the actual four-round handlers with the
challenge-dependent initialization. The same test serves both key distributions. -/
def challengeMachine (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (ch : Lattice.Challenge P) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (CutLend P) (CutReply P) :=
  { protocol P encS keyS κ {0} with init := challengeSampler encS keyS ch }

def keyTrial {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (ψ : DeviceState (Wires.card W) Ref Unit) (law : ProbComp (Lattice.Challenge P)) : ℝ :=
  ((law.eval.bind fun ch => (challengeMachine encS keyS κ ch).run Y ψ) true).toReal

omit [Nonempty P.RowPub] in
private theorem trialLaw {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (Y : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (ψ : DeviceState (Wires.card W) Ref Unit) (law : ProbComp (Lattice.Challenge P)) :
    keyTrial encS keyS κ Y ψ law = ((((law >>= challengeSampler encS keyS).eval).bind
      (realBit encS keyS κ Y (zeroExtend ψ (Wires.card Empty)))) true).toReal := by
  unfold keyTrial
  simp only [QMachine.run_eq_bind,ProbComp.eval_bind,PMF.bind_bind]
  rfl

private theorem triangleBound (a b c ε : ℝ) (h : |b-c| ≤ ε) : |a-c| ≤ |a-b|+ε :=
  (abs_sub_le a b c).trans (by linarith)

theorem senderExecution {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L)
    (hpad : ∀ x : P.Pad, x+x=0) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (cfg : SimConfig P) (rows : ∀ i, i ∈ cfg.rows) (solve : cfg.solve.Correct)
    {p : ℝ} (hp : 0 ≤ p)
    (bound : ∀ n k, FirstCheckWithRank P (fun _ _ _ => Function.curry k) p (SenderSim.programmed n k))
    {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W (Sum.elim (LP P) (L κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) Q R)) Bool)
    (ψ : DeviceState (Wires.card W) Ref Unit) (q : ℕ)
    (cost : OracleComp.IsCostBounded (portCost (routedBindCost (P := P)))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host W).link Z) q) :
    let Y := ProbOracleComp.simulate (senderCall (P := P) (W := W ⊕ A.Reg κ))
      ((((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host W).link Z)
    let t := keyTrial encS keyS κ Y ((zeroExtend ψ (Wires.card (A.Reg κ)) : DeviceState (Wires.card (W ⊕ A.Reg κ)) Ref Unit))
    |(((qExecMachine (protocol P encS keyS) A κ {0}).run Z ψ) true).toReal -
      (((qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (SenderSim.adversary A keyS cfg) κ {0}).run Z ψ) true).toReal| ≤
      |t (Sender.keyUniform P) - t (Sender.keyReal P keyS)| + fsLoss q p := by
  intro Y t
  let ψ' := (zeroExtend ψ (Wires.card (A.Reg κ)) : DeviceState (Wires.card (W ⊕ A.Reg κ)) Ref Unit)
  have endpoints := nativeSamplerEndpoints hpad encS keyS κ {0}
  have hreal : t (Sender.keyUniform P) = (((protocol P encS keyS κ {0}).run Y ψ') true).toReal := by
    unfold t
    erw [trialLaw,endpoints.1,QMachine.run_eq_bind]
    rfl
  have hstat := switchedBound hpad encS keyS κ cfg rows solve hp bound Y q (senderCost (P := P) (W := W ⊕ A.Reg κ) _ cost) ψ'
  have hrealKey := trialLaw encS keyS κ Y ψ' (Sender.keyReal P keyS)
  rw [endpoints.2] at hrealKey
  let B := (A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))
  have route (M : QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (CutLend P) (CutReply P)) :
      (B.comp (M.routeCorrupt {0})).run Z ψ = M.run Y ψ' :=
    (QMachine.run_comp B (M.routeCorrupt {0}) Z ψ).trans (senderRun M ((B.host W).link Z) ψ')
  have r := route (protocol P encS keyS κ {0})
  have i := (SenderSim.flat_execution A keyS cfg κ Z ψ).trans (route (SenderSim.flat keyS cfg))
  change |(((B.comp ((protocol P encS keyS κ {0}).routeCorrupt {0})).run Z ψ) true).toReal - _| ≤ _
  rw [r,i,← hreal]
  apply triangleBound (t (Sender.keyUniform P)) (t (Sender.keyReal P keyS)) ((((SenderSim.flat keyS cfg).run Y ψ') true).toReal) (fsLoss q p)
  change |keyTrial encS keyS κ Y ψ' (Sender.keyReal P keyS) - _| ≤ _
  rw [hrealKey]
  exact hstat


end QromOT.BatchOT.FS
