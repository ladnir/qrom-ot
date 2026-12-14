import EchoOT.BatchOT.Global.ReceiverDummyCost

/-! # Separate query counts on a single execution of the joint caller

A proof-only label on each import records which machine issued it. Erasing
labels recovers the exact open program, for arbitrary replies and quantum
operations. A label is never part of a random-oracle address.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.ReceiverDummyCostsByCaller
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open OracleComp (IsCostBounded)
open EchoOT.BatchOTq ReceiverDummy

inductive Origin | adversary | environment deriving DecidableEq

section Machine
variable {ι ι' ιE α : Type} {I : ι → Type} {I' : ι' → Type} {E : ιE → Type}

abbrev Tagged (I : ι → Type) (oq : Origin × ι) := I oq.2

private def withOrigin (o : Origin) (q : ι) : ProbOracleComp (Tagged I) (I q) :=
  ProbOracleComp.query (spec := Tagged I) (o,q)

def forget (oq : Origin × ι) : ProbOracleComp I (Tagged I oq) := ProbOracleComp.query oq.2

private theorem forget_withOrigin (o : Origin) (Y : ProbOracleComp I α) :
    ProbOracleComp.simulate forget (ProbOracleComp.simulate (withOrigin o) Y) = Y := by
  rw [ProbOracleComp.simulate_simulate]
  simp only [withOrigin,ProbOracleComp.simulate_query,forget,ProbOracleComp.simulate_query_self]

private def projected (M : Machine I E) (send : (q : ι) → ProbOracleComp I' (I q)) : Machine I' E where
  State := M.State
  init := M.init
  handle := fun q s => ProbOracleComp.simulate send ((M.handle q).run s)

private def taggedHost (M : Machine I E) (send : (q : ι) → ProbOracleComp I' (I q))
    (who : ιE → Origin) : Machine (Tagged I') E where
  State := M.State
  init := M.init
  handle := fun q s => ProbOracleComp.simulate (withOrigin (who q))
    (ProbOracleComp.simulate send ((M.handle q).run s))

private theorem projected_link (M : Machine I E) (send : (q : ι) → ProbOracleComp I' (I q))
    (Y : ProbOracleComp E α) :
    (projected M send).link Y = ProbOracleComp.simulate send (M.link Y) := by
  apply Machine.link_simulate (projected M send) M id send _ _ Y
  · exact (id_map' M.init).symm
  · intro q s
    change _ = Prod.map id id <$> _
    rw [Prod.map_id,id_map]
    rfl

private theorem forget_link (M : Machine I E) (send : (q : ι) → ProbOracleComp I' (I q))
    (who : ιE → Origin) (Y : ProbOracleComp E α) :
    ProbOracleComp.simulate forget ((taggedHost M send who).link Y) =
      ProbOracleComp.simulate send (M.link Y) := by
  rw [← projected_link M send Y]
  symm
  apply Machine.link_simulate (projected M send) (taggedHost M send who) id forget _ _ Y
  · exact (id_map' M.init).symm
  · intro q s
    change _ = Prod.map id id <$> _
    rw [Prod.map_id,id_map]
    exact (forget_withOrigin (who q) _).symm

end Machine

variable {P : Params} {Sid W AdvQ AdvR : Type} [Session Sid] {L : ℕ → AdvQ → Type}

/-- An adversary activation runs A, whereas device, party, and public requests
from the environment pass through A. -/
def origin {V : Type} {p a g : Type} {LE : (p ⊕ a) ⊕ g → Type} :
    (QOp V ⊕ (Σ i, LE i ↪ V)) → Origin
  | .inr ⟨.inl (.inr _),_⟩ => .adversary
  | _ => .environment

def track (A : Adv P Sid AdvQ AdvR L) (Z : Env P Sid AdvQ AdvR L) (κ : ℕ) (z : List Bool) :=
  (taggedHost ((outer A κ).host (Z.Reg κ)) narrow origin).link (Z κ z)

/-- Origin tracking can be erased before any execution semantics is chosen. -/
theorem forget_track (A : Adv P Sid AdvQ AdvR L) (Z : Env P Sid AdvQ AdvR L) (κ : ℕ) (z : List Bool) :
    ProbOracleComp.simulate forget (track A Z κ z) = (joint A Z) κ z :=
  forget_link _ _ _ _

abbrev Call (P : Params) (Sid W : Type) [Session Sid] :=
  QOp W ⊕ (Σ i, ReceiverPublicCaller.Lends P Sid i ↪ W)

/-- An entire coherent evaluation is a single query even when the address
spans both the target session and other sessions in superposition. -/
def count (o : Origin) : ℕ ⊕ (Origin × Call P Sid W) → ℕ
  | .inr (b,.inr ⟨.inr .eval,_⟩) => if b = o then 1 else 0
  | _ => 0

private def both : ℕ ⊕ (Origin × Call P Sid W) → ℕ
  | .inl _ => 0
  | .inr (_,g) => portCost ReceiverPublicCaller.price (Sum.inr g)

private theorem sum_count (q : ℕ ⊕ (Origin × Call P Sid W)) :
    count .adversary q + count .environment q = both q := by
  rcases q with k | ⟨(⟨⟩ | ⟨⟩), op | ⟨(p | a) | ⟨⟩,e⟩⟩ <;> rfl

private theorem forget_budget {Y : ProbOracleComp (Tagged (ReceiverPublicCaller.Input P Sid W)) Bool} {Q : ℕ}
    (h : IsCostBounded both Y Q) :
    IsCostBounded (portCost ReceiverPublicCaller.price) (ProbOracleComp.simulate forget Y) Q := by
  induction h with
  | pure a b => exact .pure a b
  | liftBind q cont n _ ih =>
    rw [ProbOracleComp.simulate_bind]
    rcases q with k | ⟨o,g⟩
    · have hq : ProbOracleComp.simulate (forget (I := ReceiverPublicCaller.Input P Sid W))
          (OracleComp.query (spec := probOracleSpec (Tagged (ReceiverPublicCaller.Input P Sid W))) (.inl k)) =
          OracleComp.query (spec := probOracleSpec (ReceiverPublicCaller.Input P Sid W)) (.inl k) :=
            OracleComp.substitute_query _ _
      rw [hq]; exact .liftBind _ _ n ih
    · erw [ProbOracleComp.simulate_query]; exact .liftBind _ _ n ih

/-- Separate bounds on A's and Z's calls along the same adaptive open
execution yield their sum, without multiplying by the activation count. -/
theorem joint_add (A : Adv P Sid AdvQ AdvR L) (Z : Env P Sid AdvQ AdvR L)
    (κ : ℕ) (z : List Bool) {QA QZ : ℕ}
    (ha : IsCostBounded (count .adversary) (track A Z κ z) QA)
    (hz : IsCostBounded (count .environment) (track A Z κ z) QZ) :
    IsCostBounded (portCost ReceiverPublicCaller.price) ((joint A Z) κ z) (QA + QZ) := by
  rw [← forget_track]
  apply forget_budget
  exact (ReceiverDummyCost.add_budget ha hz).of_le (fun q => (sum_count q).ge)

end EchoOT.BatchOT.Global.ReceiverDummyCostsByCaller
