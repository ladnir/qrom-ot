module

import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
public import QromOT.Security.OracleSimulation.Parallel

/-! # Replacing a closed oracle beside a simulator's ideal-functionality imports -/

@[expose] public section

namespace QromOT.BatchOTq.Compact.Interchange

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Compact

variable {ιP ιF ιR : Type} (LP EP : ιP → Type) (LF EF : ιF → Type) (LR ER : ιR → Type)

/-- Reassociate the party, functionality, and oracle ports of a caller. The wire embedding
accompanying each call is passed through unchanged. -/
def assocCall {W : Type} :
    (q : QOp W ⊕ (Σ i : ιP ⊕ (ιF ⊕ ιR), Sum.elim LP (Sum.elim LF LR) i ↪ W)) →
    ProbOracleComp (QPorts W (Sum.elim (Sum.elim LP LF) LR) ((EP ⊕ₒ EF) ⊕ₒ ER))
      ((QPorts W (Sum.elim LP (Sum.elim LF LR)) (EP ⊕ₒ (EF ⊕ₒ ER))) q)
  | .inl op => ProbOracleComp.query
    (spec := QPorts W (Sum.elim (Sum.elim LP LF) LR) ((EP ⊕ₒ EF) ⊕ₒ ER)) (.inl op)
  | .inr ⟨.inl p, e⟩ => ProbOracleComp.query
    (spec := QPorts W (Sum.elim (Sum.elim LP LF) LR) ((EP ⊕ₒ EF) ⊕ₒ ER)) (.inr ⟨.inl (.inl p), e⟩)
  | .inr ⟨.inr (.inl f), e⟩ => ProbOracleComp.query
    (spec := QPorts W (Sum.elim (Sum.elim LP LF) LR) ((EP ⊕ₒ EF) ⊕ₒ ER)) (.inr ⟨.inl (.inr f), e⟩)
  | .inr ⟨.inr (.inr r), e⟩ => ProbOracleComp.query
    (spec := QPorts W (Sum.elim (Sum.elim LP LF) LR) ((EP ⊕ₒ EF) ⊕ₒ ER)) (.inr ⟨.inr r, e⟩)

private theorem lift_device {U W β : Type} (e : U ↪ W) (p : ProbOracleComp (ClosedPorts U) β) :
    ProbOracleComp.simulate (liftImports LP EP)
      (ProbOracleComp.simulate (deviceAt (L := LF) (E := EF) e) p) =
    ProbOracleComp.simulate (deviceAt (L := Sum.elim LP LF) (E := EP ⊕ₒ EF) e) p := by
  rw [ProbOracleComp.simulate_simulate]
  apply congrArg (fun h => ProbOracleComp.simulate h p)
  funext q
  rcases q with op | ⟨i, _⟩
  · simp only [deviceAt, ProbOracleComp.simulate_query, liftImports_inl]
  · exact i.elim

variable {LF EF LR ER}
variable {OR OF : Type} (B : Parallel.Closed OR LR ER)
  (K : Parallel.Closed OF (Sum.elim LP LF) (EP ⊕ₒ EF))

/-- The inner world in the lifted simulator, with the externally forwarded party port. -/
abbrev lifted :=
  ((Parallel.keepRight B LF EF).liftRight LP EP).comp K

/-- With the same machine answering the party and functionality ports, they can be grouped
into a single interface and the independent oracle kept beside it. -/
abbrev grouped := (Parallel.keepRight B (Sum.elim LP LF) (EP ⊕ₒ EF)).comp K

private theorem handle_oracle (q : ιR) (s : B.State × K.State) :
    ((lifted LP EP B K).handle (.inr (.inr q))).run s =
    ((grouped LP EP B K).handle (.inr q)).run s := by
  erw [QMachine.comp_handle_run_below, QMachine.comp_handle_run_below]
  change Equiv.prodAssoc _ _ _ <$> (K.below OR _).runFrom
    (ProbOracleComp.simulate (liftImports LP EP)
      (ProbOracleComp.simulate (deviceAt (L := LF) (E := EF) (Function.Embedding.refl _))
        ((B.handle q).run s.1))) s.2 = _
  exact congrArg (fun p => Equiv.prodAssoc _ _ _ <$> (K.below OR _).runFrom p s.2)
    (lift_device LP EP LF EF (Function.Embedding.refl _) ((B.handle q).run s.1))

private theorem runFrom_grouped {W β : Type}
    (Z : ProbOracleComp (QPorts W (Sum.elim LP (Sum.elim LF LR)) (EP ⊕ₒ (EF ⊕ₒ ER))) β)
    (s : B.State × K.State) :
    ((lifted LP EP B K).host W).runFrom Z s =
    ((grouped LP EP B K).host W).runFrom
      (ProbOracleComp.simulate (assocCall LP EP LF EF LR ER) Z) s := by
  have h := Machine.runFrom_simulate_left ((grouped LP EP B K).host W) ((lifted LP EP B K).host W)
    id (assocCall LP EP LF EF LR ER) (fun q => ProbOracleComp.query q) (fun q st => ?_) Z s
  · erw [ProbOracleComp.simulate_query_self, Prod.map_id, id_map] at h
    exact h.symm
  · erw [ProbOracleComp.simulate_query_self, Prod.map_id, id_map]
    rcases q with op | ⟨p | f | r, e⟩
    · exact (Machine.runFrom_query _ _ _).trans rfl
    · exact (Machine.runFrom_query _ _ _).trans rfl
    · exact (Machine.runFrom_query _ _ _).trans rfl
    · refine (Machine.runFrom_query _ _ _).trans ?_
      exact congrArg (ProbOracleComp.simulate (wireMap (resolve e)))
        (handle_oracle LP EP B K r st).symm

/-- Reassociating the public ports preserves the distribution for the same program and input. -/
theorem run_grouped [Wires OR] [Wires OF] {W Ref β : Type} [Wires W] [Fintype Ref]
    [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W (Sum.elim LP (Sum.elim LF LR)) (EP ⊕ₒ (EF ⊕ₒ ER))) β)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (lifted LP EP B K).run Z ρ =
    (grouped LP EP B K).run (ProbOracleComp.simulate (assocCall LP EP LF EF LR ER) Z) ρ := by
  rw [QMachine.run_eq_bind, QMachine.run_eq_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  exact congrArg (fun Y => PMF.map Prod.fst (ProbOracleComp.runWith
    (closedHandler (W ⊕ (OR ⊕ OF))) (Prod.fst <$> Y) (zeroExtend ρ (Wires.card (OR ⊕ OF)))))
    (runFrom_grouped LP EP B K Z s)

/-- Replacing the oracle preserves a closed execution with a second, independently initialized
machine handling the other ports. -/
theorem backend_congr {OF OR OR' ιE ιJ : Type} {LJ J : ιJ → Type} {LE E : ιE → Type}
    [Wires OF] [Wires OR] [Wires OR'] (K : Parallel.Closed OF LJ J)
    {B : Parallel.Closed OR LE E} {B' : Parallel.Closed OR' LE E} (h : RunEq B B') :
    RunEq ((Parallel.keepRight B LJ J).comp K) ((Parallel.keepRight B' LJ J).comp K) := by
  intro W Ref α _ _ _ Z ρ
  have unchanged : RunEq K K := fun _ _ => rfl
  exact (Parallel.keepRight_run K B Z ρ).trans <|
    (Parallel.congr unchanged h Z ρ).trans (Parallel.keepRight_run K B' Z ρ).symm

/-- The same substitution after the party port has been forwarded past the simulator. -/
theorem lifted_congr {OR' : Type} [Wires OR] [Wires OR'] [Wires OF]
    {B' : Parallel.Closed OR' LR ER} (h : RunEq B B') :
    RunEq (lifted LP EP B K) (lifted LP EP B' K) := by
  intro W Ref α _ _ _ Z ρ
  exact (run_grouped LP EP B K Z ρ).trans <|
    (backend_congr K h (ProbOracleComp.simulate (assocCall LP EP LF EF LR ER) Z) ρ).trans
      (run_grouped LP EP B' K Z ρ).symm

/-- A reduction can call either the game world or its independent random oracle on every
activation. Replacing the oracle preserves the law under this particular game world. -/
theorem reduction_world_congr {OA OJ OR OR' ιJ ιE ιO : Type}
    {LJ J : ιJ → Type} {LR R : ιO → Type} {LE E : ιE → Type}
    [Wires OA] [Wires OJ] [Wires OR] [Wires OR']
    (A : QMachine OA (Sum.elim LJ LR) (J ⊕ₒ R) LE E)
    (K : Parallel.Closed OJ LJ J) {B : Parallel.Closed OR LR R} {B' : Parallel.Closed OR' LR R}
    (h : RunEq B B') :
    RunEq ((A.comp (Parallel.keepRight B LJ J)).comp K)
      ((A.comp (Parallel.keepRight B' LJ J)).comp K) := by
  intro W Ref α _ _ _ Z ρ
  exact (QMachine.run_comp_assoc _ _ _ Z ρ).trans <|
    (RunEq.comp (backend_congr K h) A Z ρ).trans (QMachine.run_comp_assoc _ _ _ Z ρ).symm

open QromOT.BatchOT QromOT.BatchOTq
open QromOT.BatchOTq.Receiver.Sim (FLend FSpec)

/-- Exact substitution in the native ideal batch-OT world, at any security parameter and
corruption set. The controller can branch on functionality and oracle replies. -/
theorem idealWorld_congr {P : Params} {OA OR OR' ι : Type} [Wires OA] [Wires OR] [Wires OR']
    {LR R : ι → Type}
    (A : QMachine OA (Sum.elim (FLend P) LR) (FSpec P ⊕ₒ R) (Sum.elim (QromOT.BatchOTq.LP P) (LN P))
      (netSpec (RoutedNetQ 2 (BatchInput P) (NetQ P)) (RoutedNetR (OTOutput P.Output) (NetR P))))
    {B : Parallel.Closed OR LR R} {B' : Parallel.Closed OR' LR R} (h : RunEq B B')
    (κ : ℕ) (C : Finset (Fin 2)) :
    RunEq (idealWorld (A.comp (Parallel.keepRight B (FLend P) (FSpec P))) κ C)
      (idealWorld (A.comp (Parallel.keepRight B' (FLend P) (FSpec P))) κ C) := by
  intro W Ref α _ _ _ Z ρ
  unfold idealWorld
  rw [QMachine.liftRight_comp, QMachine.liftRight_comp]
  refine (QMachine.run_comp_assoc _ _ _ Z ρ).trans ?_
  let F := ((idealProtocol P) κ C).routeCorrupt C
  let L := QromOT.BatchOTq.LP P
  let S := partySpec 2 (BatchInput P) (OTOutput P.Output)
  exact (RunEq.comp (lifted_congr L S B F h) (A.liftRight L S) Z ρ).trans
    (QMachine.run_comp_assoc _ _ _ Z ρ).symm

end QromOT.BatchOTq.Compact.Interchange
