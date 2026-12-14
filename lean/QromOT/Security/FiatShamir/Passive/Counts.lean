import QromOT.Security.FiatShamir.Passive.Bridge
import QromOT.Security.FiatShamir.Receiver.Counts

/-! # The passive adapter preserves the two interactive oracle query bounds -/
noncomputable section
namespace QromOT.BatchOT.FS.PassiveExchange
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open OracleComp (IsCostBounded IsCostBoundedPot)
open ReceiverExchange (innerPrice outerPrice lowerPrice wireCall Ports OuterRep RSpec4)
variable {P : Params}

private theorem wirePrice {V : Type} (main : Bool) (q : NetQ P) (e : LN P q ↪ V) :
    IsCostBounded (portCost (innerPrice main)) (wireCall q e) (innerPrice main (.inr q)) := by
  exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

private def price {V ι : Type} {L : ι → Type} (c : ι → ℕ) : QOp V ⊕ (Σ q, L q ↪ V) → ℕ
  | .inl _ => 0
  | .inr ⟨q,_⟩ => c q

private theorem splitPrice {V ι : Type} {L : ι → Type} (c : ι → ℕ) :
    portCost (WZ := V) (LE := L) c = Sum.elim (fun _ => 0) (price c) := by
  funext q; rcases q with _ | _ | _ <;> rfl

private theorem fetchPrice {V : Type} (main : Bool) :
    IsCostBounded (portCost (innerPrice main)) (fetch (P := P) (deliverCall (V := V))) 0 := by
  unfold fetch
  repeat' first
    | exact IsCostBounded.pure _ _
    | refine (wirePrice main (.deliver _) _).bind (m := 0) fun a => ?_
    | split

private theorem netPrice (main : Bool) (q : Query P) (s : Ready P) :
    IsCostBounded (portCost (innerPrice main)) (net q s) (outerPrice main (.inr (.inr q))) := by
  cases q with
  | deliver i =>
    simp only [net,deliveryWith]
    split <;> first | exact .pure _ _ | (split <;> exact .pure _ _) |
      exact (wirePrice main (.deliver i) _).bind (m := 0) fun _ => .pure _ _
  | read i | inject i _ => exact .pure _ _
  | main => exact (wirePrice main (.ro .mainQuery) _).bind (m := 0) fun _ => .pure _ _
  | bind => exact (wirePrice main (.ro .bindQuery) _).bind (m := 0) fun _ => .pure _ _
  | first | challenge => exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _

private theorem cachePrice (main : Bool) (q : Query P) (s : Cache P) :
    IsCostBounded (portCost (innerPrice main)) (cachedNet q s) (outerPrice main (.inr (.inr q))) := by
  have tail (r : Ready P) := (netPrice main q r).bind (m := 0) (fun a =>
    IsCostBounded.pure (a.1,Cache.ready a.2) 0)
  rw [← Nat.zero_add (outerPrice main (.inr (.inr q)))]
  cases s with
  | ready r => exact (IsCostBounded.pure r 0).bind tail
  | fresh H => exact ((OracleComp.isCostBounded_map_iff (install H) _ _).2 (fetchPrice main)).bind tail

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
  apply QMachine.isCostBounded_host_link_of_pot _ W (fun _ => 0) 0 (fun _ => le_rfl) _ h
  intro q s
  rw [Nat.add_comm (outerPrice main q) 0]
  refine IsCostBoundedPot.of_isCostBounded (m := 0) ?_ (fun _ => le_rfl)
  rcases q with ⟨i,x⟩ | a | q
  · erw [QMachine.liftRight_handle_inl]
    exact (OracleComp.isCostBounded_map_iff _ _ _).2 (.query _)
  · exact .pure _ _
  · erw [QMachine.liftRight_handle_inr]
    exact liftPrice main (cachedNet q s) (cachePrice main q s)

theorem adaptedPrice [Nonempty P.Seed] {Q R : Type} {L : ℕ → Q → Type} (A : SenderSim.RealAdv P Q R L)
    (main : Bool) (κ : ℕ) {W α : Type} (Z : ProbOracleComp (QPorts W (Sum.elim (LP P) (L κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) Q R)) α) {n : ℕ}
    (h : IsCostBounded (portCost (outerPrice main))
      ((((A κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host W).link Z) n) :
    IsCostBounded (portCost (lowerPrice main))
      (((((interactiveAdversary A) κ ∅).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).host W).link Z) n := by
  change IsCostBounded _ (((((A κ ∅).comp adapter).liftRight _ _).host W).link Z) n
  erw [QMachine.liftRight_comp (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output)) (A κ ∅) adapter,
    QMachine.host_comp_link,Machine.link_comp]
  exact Sender.Case.isCostBounded_simulate_wireMap _ (linkPrice main _ h)

end QromOT.BatchOT.FS.PassiveExchange
