import QromOT.Global.Oracle.NativeBridge
import QromOT.Global.Receiver.FSContext
import QromOT.Security.FiatShamir.Receiver.Counts

/-! # Compile a wide public caller to the native receiver's four hash ports -/

noncomputable section
namespace QromOT.BatchOT.Global.ReceiverWide

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SessionRouting FourPort Programmable NativeSequence
open OracleComp (IsCostBounded)

variable {P : Params} {Sid W : Type} {a b : ℕ} [DecidableEq Sid]

abbrev Scratch (P : Params) := Σ h : HashPort, Fin (h.inputBits P + h.outputBits P)
abbrev Register (P : Params) (W : Type) := W ⊕ Scratch P

instance : Wires (Scratch P) := ⟨_, Fintype.equivFin _⟩

abbrev Source (P : Params) (W : Type) (a b : ℕ) :=
  QPorts W (ReceiverFSContext.ExportsL P a b) (ReceiverFSContext.ExportsSpec P)

abbrev Target (P : Params) (W : Type) := QPorts W (FS.SenderSim.RL P) (FS.ReceiverExchange.RSpec4 P)

/-- Different eval instructions may lend different subsets of the original
caller register. Each reuses the same disjoint private routing scratch. -/
def placement (e : Fin (a+b) ↪ W) : PhysicalRouting.Wires P a b ↪ Register P W :=
  (Equiv.sumComm (Scratch P) (Fin (a+b))).toEmbedding.trans
    (Function.Embedding.sumMap e (Function.Embedding.refl (Scratch P)))

def placeQuery (e : Fin (a+b) ↪ W) :
    (q : QOp (PhysicalRouting.Wires P a b) ⊕ (Σ g, FS.lend P g ↪ PhysicalRouting.Wires P a b)) →
      ProbOracleComp (Target P (Register P W)) (NativeSequence.Ports P (PhysicalRouting.Wires P a b) q)
  | .inl op => ProbOracleComp.query (spec := Target P (Register P W)) (.inl (op.map (placement e)))
  | .inr ⟨g,f⟩ => do
    let r ← ProbOracleComp.query (spec := Target P (Register P W)) (.inr ⟨.inr (.inr g),f.trans (placement e)⟩)
    return match r with | .inr f => f | .inl _ => none

def wideQuery (L : Layout P Sid a b) (sid : Sid) (foreign : Word a → Word b)
    (e : Fin (a+b) ↪ W) : ProbOracleComp (Target P (Register P W)) Unit :=
  (fun _ => ()) <$> ProbOracleComp.simulate (placeQuery e)
    (run (PhysicalRouting.routing L sid foreign) order)

def classical (q : ReceiverFSContext.ClassicalQuery P) :
    ProbOracleComp (Target P (Register P W)) (Option (FS.Message P)) := do
  let e : FS.lend P q.native ↪ Register P W := match q with
    | .deliver _ => (Function.Embedding.ofIsEmpty : Empty ↪ Register P W)
    | .read _ => (Function.Embedding.ofIsEmpty : Empty ↪ Register P W)
    | .inject _ _ => (Function.Embedding.ofIsEmpty : Empty ↪ Register P W)
  let r ← ProbOracleComp.query (spec := Target P (Register P W)) (.inr ⟨.inr (.inr q.native),e⟩)
  return match r with | .inr f => f | .inl _ => none

/-- Wire substitution for the arbitrary public caller. Only the wide oracle
instruction expands; classical scheduling and party operations are forwarded. -/
def translate (L : Layout P Sid a b) (sid : Sid) (foreign : Word a → Word b) :
    (q : QOp W ⊕ (Σ g, ReceiverFSContext.ExportsL P a b g ↪ W)) →
      ProbOracleComp (Target P (Register P W)) (Source P W a b q)
  | .inl op => ProbOracleComp.query (spec := Target P (Register P W)) (.inl (op.map Function.Embedding.inl))
  | .inr ⟨.inl (.inl p),e⟩ =>
    ProbOracleComp.query (spec := Target P (Register P W)) (.inr ⟨.inl p,e.trans Function.Embedding.inl⟩)
  | .inr ⟨.inl (.inr q),_⟩ => classical q
  | .inr ⟨.inr .eval,e⟩ => wideQuery L sid foreign e

def compile {α : Type} (L : Layout P Sid a b) (sid : Sid) (foreign : Word a → Word b)
    (Z : ProbOracleComp (Source P W a b) α) : ProbOracleComp (Target P (Register P W)) α :=
  ProbOracleComp.simulate (translate L sid foreign) Z

/-- Lift single-call equivalences to arbitrary adaptive callers, retaining
both the reply and the represented final classical and quantum state. The
invariant permits the bank to evolve between public queries. -/
theorem run_compile {S T α : Type} (L : Layout P Sid a b) (sid : Sid) (foreign : Word a → Word b)
    (wide : (q : QOp W ⊕ (Σ g, ReceiverFSContext.ExportsL P a b g ↪ W)) →
      StateT S PMF (Source P W a b q))
    (native : (q : QOp (Register P W) ⊕ (Σ g, FS.SenderSim.RL P g ↪ Register P W)) →
      StateT T PMF (Target P (Register P W) q))
    (represent : S → T) (inv : S → Prop)
    (preserve : ∀ q s, inv s → ∀ v s', (v,s') ∈ (wide q s).support → inv s')
    (device : ∀ (op : QOp W) s, inv s →
      (wide (.inl op) s).map (Prod.map id represent) =
        ProbOracleComp.runWith native (translate L sid foreign (.inl op)) (represent s))
    (party : ∀ p (e : LP P p ↪ W) s, inv s →
      (wide (.inr ⟨.inl (.inl p),e⟩) s).map (Prod.map id represent) =
        ProbOracleComp.runWith native (translate L sid foreign (.inr ⟨.inl (.inl p),e⟩)) (represent s))
    (schedule : ∀ (q : ReceiverFSContext.ClassicalQuery P) (e : Empty ↪ W) s, inv s →
      (wide (.inr ⟨.inl (.inr q),e⟩) s).map (Prod.map id represent) =
        ProbOracleComp.runWith native (classical q) (represent s))
    (evaluate : ∀ (e : Fin (a+b) ↪ W) s, inv s →
      (wide (.inr ⟨.inr .eval,e⟩) s).map (Prod.map id represent) =
        ProbOracleComp.runWith native (wideQuery L sid foreign e) (represent s))
    (Z : ProbOracleComp (Source P W a b) α) (s : S) (hs : inv s) :
    (ProbOracleComp.runWith wide Z s).map (Prod.map id represent) =
      ProbOracleComp.runWith native (compile L sid foreign Z) (represent s) := by
  rw [compile,ProbOracleComp.runWith_simulate]
  apply ProbOracleComp.runWith_map_state_of_invariant wide _ represent inv preserve _ Z s hs
  rintro (op | ⟨(p | q) | ⟨⟩,e⟩) t ht
  · exact device op t ht
  · exact party p e t ht
  · exact schedule q e t ht
  · exact evaluate e t ht

private abbrev uiCost {V ι : Type} {L : ι → Type} (c : ι → ℕ) :
    QOp V ⊕ (Σ i, L i ↪ V) → ℕ
  | .inl _ => 0
  | .inr ⟨i,_⟩ => c i

private theorem cost_split {V ι : Type} {L : ι → Type} (c : ι → ℕ) :
    portCost (WZ := V) (LE := L) c = Sum.elim (fun _ => 0) (uiCost c) := by
  funext q
  rcases q with _ | _ | _ <;> rfl

private def selected (main : Bool) : HashPort := if main then .main else .bind

private def hashCharge (main : Bool) : QOp (PhysicalRouting.Wires P a b) ⊕
    (Σ g, FS.lend P g ↪ PhysicalRouting.Wires P a b) → ℕ
  | q => RoutingCosts.portCost (selected main) (.inr q)

private theorem hash_split (main : Bool) :
    RoutingCosts.portCost (P := P) (W := PhysicalRouting.Wires P a b) (selected main) =
      Sum.elim (fun _ => 0) (hashCharge main) := by
  funext q
  cases q <;> rfl

private theorem nativeCharge (main : Bool) (g : FS.Query P) (f : FS.lend P g ↪ PhysicalRouting.Wires P a b) :
    hashCharge (P := P) main (.inr ⟨g,f⟩) = FS.ReceiverExchange.outerPrice main (.inr (.inr g)) := by
  cases main <;> cases g <;> rfl

private theorem wideQuery_cost (main : Bool) (L : Layout P Sid a b) (sid : Sid) (foreign : Word a → Word b)
    (e : Fin (a+b) ↪ W) : IsCostBounded (portCost (FS.ReceiverExchange.outerPrice main))
      (wideQuery L sid foreign e) 1 := by
  unfold wideQuery
  apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
  rw [cost_split]
  apply ProbOracleComp.isCostBounded_simulate (cost := hashCharge main)
  · rintro (op | ⟨g,f⟩)
    · exact IsCostBounded.query _
    · unfold placeQuery
      rw [nativeCharge]
      exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
  · rw [← hash_split]
    exact RoutingCosts.queries_per_port _ _

private theorem translate_cost (main : Bool) (L : Layout P Sid a b) (sid : Sid) (foreign : Word a → Word b)
    (q : QOp W ⊕ (Σ g, ReceiverFSContext.ExportsL P a b g ↪ W)) :
    IsCostBounded (portCost (FS.ReceiverExchange.outerPrice main)) (translate L sid foreign q)
      (uiCost (ReceiverFSContext.publicCost (P := P)) q) := by
  rcases q with op | ⟨(p | q) | ⟨⟩,e⟩
  · exact IsCostBounded.query _
  · exact IsCostBounded.query _
  · cases q <;> unfold translate classical <;>
      exact (IsCostBounded.query _).bind (m := 0) fun _ => .pure _ 0
  · exact wideQuery_cost main L sid foreign e

/-- Both local charged port counts are bounded by the original query budget.
The total of all four local hash counts is at most four per wide query. -/
theorem compile_cost {α : Type} (main : Bool) (L : Layout P Sid a b) (sid : Sid) (foreign : Word a → Word b)
    (Z : ProbOracleComp (Source P W a b) α) {Q : ℕ}
    (hZ : IsCostBounded (portCost (ReceiverFSContext.publicCost (P := P))) Z Q) :
    IsCostBounded (portCost (FS.ReceiverExchange.outerPrice main)) (compile L sid foreign Z) Q := by
  unfold compile
  rw [cost_split] at hZ ⊢
  apply ProbOracleComp.isCostBounded_simulate _ hZ
  intro q
  rw [← cost_split]
  exact translate_cost main L sid foreign q

open FixedTables

/-- A frozen foreign evaluator remains valid after arbitrary updates within
the target SID. The target wires use the effective table at this state. -/
theorem answer_factor (L : Layout P Sid a b) (sid : Sid) (base now : State P Sid)
    (native : FS.State P) (target : ofState native = now.tables sid)
    (foreign : ∀ s, s ≠ sid → now.tables s = base.tables s) :
    direct L native sid (answer L base) = answer L now := by
  funext x
  rcases hd : L.decode x with _ | ⟨s,h⟩
  · simp [hd,direct,answer]
  by_cases hs : s = sid
  · subst s
    have hp := portAnswer_native native h
    rw [target] at hp
    simp [direct,answer,hd,hp]
    rfl
  · simp [direct,answer,hd,hs,foreign s hs]

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

def wholeLayout (P : Params) (W : Type) [Wires W] :
    PhysicalRouting.Wires P (Wires.card W) 0 ≃ Register P W :=
  (Equiv.sumComm _ _).trans ((finCongr (Nat.add_zero _)).trans Wires.equiv.symm |>.sumCongr (Equiv.refl _))

/-- Install one normalized clean scratch register on an arbitrary caller
joint state, using the same isometry as the physical four-port proof. -/
def prepare [Wires W] (ρ : DeviceState (Wires.card W) Ref Unit) :
    DeviceState (Wires.card (Register P W)) Ref Unit :=
  relabelState (wholeLayout P W) (NativeBridge.prepareDevice P (Wires.card W) 0 ρ)

end QromOT.BatchOT.Global.ReceiverWide
