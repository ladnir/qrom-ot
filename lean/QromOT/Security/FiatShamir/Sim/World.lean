import QromOT.Security.FiatShamir.Key.Test

/-! # Substitution of a compressed backend inside the four-round ideal execution -/
noncomputable section
namespace QromOT.BatchOT.FS.SimWorld
open QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Receiver.Sim (FLend FSpec)
variable {P : Params}

abbrev world {O : Type} (M : FS.Simulator P O) (κ : ℕ) (C : Finset (Fin 2)) :=
  (M.liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
    ((BatchOTq.Passive.SimP.FqB P κ).routeCorrupt C)

abbrev controller (P : Params) {ι : Type} (L E : ι → Type) :=
  QMachine Empty (Sum.elim (FLend P) L) (FSpec P ⊕ₒ E) (CutLend P)
    (netSpec (RoutedNetQ 2 (BatchInput P) (Query P)) (ReceiverExchange.OuterRep P))

theorem world_congr {OR OR' ι : Type} [Wires OR] [Wires OR'] {L E : ι → Type}
    (S : controller P L E) {B : Compact.Parallel.Closed OR L E} {B' : Compact.Parallel.Closed OR' L E}
    (h : Compact.RunEq B B') (κ : ℕ) (C : Finset (Fin 2)) :
    Compact.RunEq (world (S.comp (Compact.Parallel.keepRight B (FLend P) (FSpec P))) κ C)
      (world (S.comp (Compact.Parallel.keepRight B' (FLend P) (FSpec P))) κ C) := by
  intro W Ref α _ _ _ Z ψ
  unfold world
  rw [QMachine.liftRight_comp,QMachine.liftRight_comp]
  refine (QMachine.run_comp_assoc _ _ _ Z ψ).trans ?_
  let F := ((BatchOTq.Passive.SimP.FqB P κ).routeCorrupt C)
  let party := partySpec 2 (BatchInput P) (OTOutput P.Output)
  exact (Compact.RunEq.comp (Compact.Interchange.lifted_congr (LP P) party B F h) (S.liftRight (LP P) party) Z ψ).trans
    (QMachine.run_comp_assoc _ _ _ Z ψ).symm

def attach {O : ℕ → Type} [∀ κ, Wires (O κ)] {Q R : Type} {L : ℕ → Q → Type}
    (A : SenderSim.RealAdv P Q R L) (S : (κ : ℕ) → Finset (Fin 2) → FS.Simulator P (O κ)) :
    BatchOTq.IdealAdv P Q R L where
  Reg κ := A.Reg κ ⊕ O κ
  machine κ C := (A κ C).comp (S κ C)

theorem attach_congr {O O' : ℕ → Type} [∀ κ, Wires (O κ)] [∀ κ, Wires (O' κ)] {Q R : Type} {L : ℕ → Q → Type}
    (A : SenderSim.RealAdv P Q R L) (S : (κ : ℕ) → Finset (Fin 2) → FS.Simulator P (O κ))
    (S' : (κ : ℕ) → Finset (Fin 2) → FS.Simulator P (O' κ)) (κ : ℕ) (C : Finset (Fin 2))
    (h : Compact.RunEq (world (S κ C) κ C) (world (S' κ C) κ C)) :
    Compact.RunEq (qExecMachine (Compact.idealProtocol P) (attach A S) κ C)
      (qExecMachine (Compact.idealProtocol P) (attach A S') κ C) := by
  intro W Ref α _ _ _ Z ψ
  change (((((A κ C).comp (S κ C)).liftRight _ _).comp _).run Z ψ) =
    (((((A κ C).comp (S' κ C)).liftRight _ _).comp _).run Z ψ)
  rw [QMachine.liftRight_comp,QMachine.liftRight_comp]
  apply (QMachine.run_comp_assoc _ _ _ Z ψ).trans
  exact (h.comp ((A κ C).liftRight _ _) Z ψ).trans (QMachine.run_comp_assoc _ _ _ Z ψ).symm

end QromOT.BatchOT.FS.SimWorld
