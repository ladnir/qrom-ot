import QromOT.Security.FiatShamir.Receiver.Bridge
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.ImportedCalls
import CslibFrontier.Crypto.Protocols.UC.Quantum.Potential

/-! # Main-table and packet-hash query counts through the receiver adapter -/
noncomputable section
namespace QromOT.BatchOT.FS.ReceiverExchange
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open OracleComp (IsCostBounded IsCostBoundedWithPotential)
variable {P : Params}

def innerPrice (main : Bool) : RoutedNetQ 2 (BatchInput P) (NetQ P) → ℕ
  | .inr (.ro .mainQuery) => if main then 1 else 0
  | .inr (.ro .bindQuery) => if main then 0 else 1
  | _ => 0

def outerPrice (main : Bool) : SenderSim.RPort P → ℕ
  | .inr (.inr .main) => if main then 1 else 0
  | .inr (.inr .bind) => if main then 0 else 1
  | _ => 0

def lowerPrice (main : Bool) : (Fin 2 × BatchInput P) ⊕ RoutedNetQ 2 (BatchInput P) (NetQ P) → ℕ
  | .inl _ => 0
  | .inr q => innerPrice main q

private theorem wirePrice {V : Type} (main : Bool) (q : NetQ P) (e : LN P q ↪ V) :
    IsCostBounded (portCost (innerPrice main)) (wireCall q e) (innerPrice main (.inr q)) := by
  exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

private def price {V ι : Type} {L : ι → Type} (c : ι → ℕ) : QOp V ⊕ (Σ q, L q ↪ V) → ℕ
  | .inl _ => 0
  | .inr ⟨q,_⟩ => c q

private theorem splitPrice {V ι : Type} {L : ι → Type} (c : ι → ℕ) :
    portCost (WZ := V) (LE := L) c = Sum.elim (fun _ => 0) (price c) := by
  funext q; rcases q with _ | _ | _ <;> rfl

private theorem processPrice {V : Type} (main : Bool) (s : Local P) (m : Message P) :
    IsCostBounded (portCost (innerPrice main)) (process (V := V) s m) 0 := by
  have h : IsCostBounded (portCost (innerPrice main))
      (ProbOracleComp.simulate (injectCall (V := V)) (exchange s.hashes m)) 0 := by
    rw [splitPrice]
    apply ProbOracleComp.isCostBounded_simulate (cost := fun _ => 0)
    · intro f
      rw [← splitPrice]
      exact wirePrice main (.inject 1 f) _
    · exact IsCostBounded.of_forall_cost_eq_zero (fun x => by cases x <;> rfl) _
  exact h.bind (m := 0) fun _ => .pure _ _

private theorem netPrice (main : Bool) (q : Query P) (s : Local P) :
    IsCostBounded (portCost (innerPrice main)) (net q s) (outerPrice main (.inr (.inr q))) := by
  cases q with
  | deliver i =>
    simp only [net]
    split
    · split
      · exact processPrice _ _ _
      · exact .pure _ _
    · exact .pure _ _
  | inject i m =>
    simp only [net]
    split
    · exact processPrice _ _ _
    · exact .pure _ _
  | read i =>
    simp only [net]
    split
    · exact (wirePrice main (.read 0) _).bind (m := 0) fun _ => .pure _ _
    · exact .pure _ _
  | main => exact (wirePrice main (.ro .mainQuery) _).bind (m := 0) fun _ => .pure _ _
  | bind => exact (wirePrice main (.ro .bindQuery) _).bind (m := 0) fun _ => .pure _ _
  | first | challenge => exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

private theorem liftPrice {V X : Type} (main : Bool) (Z : ProbOracleComp (Ports P V) X) {n : ℕ}
    (h : IsCostBounded (portCost (innerPrice main)) Z n) :
    IsCostBounded (portCost (lowerPrice main))
      (ProbOracleComp.simulate (liftImports (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))) Z) n := by
  rw [splitPrice] at h ⊢
  refine ProbOracleComp.isCostBounded_simulate (fun q => ?_) h
  rcases q with op | ⟨q,e⟩ <;> exact IsCostBounded.query _

theorem linkPrice [Nonempty P.Seed] (main : Bool) {W α : Type}
    (Z : ProbOracleComp (QPorts W (SenderSim.RL P) (RSpec4 P)) α) {n : ℕ}
    (h : IsCostBounded (portCost (outerPrice main)) Z n) :
    IsCostBounded (portCost (lowerPrice main))
      ((((adapter (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host W).link Z) n := by
  apply QMachine.isCostBounded_host_link_of_potential _ W (fun _ => 0) 0 (fun _ _ => le_rfl) _ h
  intro q s
  apply IsCostBoundedWithPotential.zero_iff.mpr
  rcases q with ⟨i,x⟩ | a | q
  · erw [QMachine.liftRight_handle_inl]
    exact (OracleComp.isCostBounded_map_iff _ _ _).2 (.query _)
  · exact .pure _ _
  · erw [QMachine.liftRight_handle_inr]
    exact liftPrice main (net q s) (netPrice main q s)

theorem adaptedPrice [Nonempty P.Seed] {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L)
    (main : Bool) (κ : ℕ) {W α : Type} (Z : ProbOracleComp (QPorts W (Sum.elim (LP P) (L κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) Q R)) α) {n : ℕ}
    (h : IsCostBounded (portCost (outerPrice main))
      ((((A κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host W).link Z) n) :
    IsCostBounded (portCost (lowerPrice main))
      (((((interactiveAdversary A) κ {1}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host W).link Z) n := by
  change IsCostBounded _ (((((A κ {1}).comp adapter).liftRight _ _).host W).link Z) n
  erw [QMachine.liftRight_comp (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)) (A κ {1}) adapter,
    QMachine.host_comp_link,Machine.link_comp]
  exact portCost_simulate_wireMap _ (linkPrice main _ h)

end QromOT.BatchOT.FS.ReceiverExchange
