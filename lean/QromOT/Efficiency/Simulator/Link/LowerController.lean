import QromOT.Efficiency.Simulator.Link.Lower
import QromOT.Efficiency.Execution.Xor

/-! # Elementary simulator controller -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedSimLowerController

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort
open QromOT.BatchOTq SessionRouting Programmable AuthenticatedReceiver
open OracleComp (QueriesSatisfy)
open CertifiedSimLower

variable {O ιI ιE : Type} {LI I : ιI → Type} {LE E : ιE → Type}

def machine (M : QMachine O LI I LE E) : QMachine O LI I LE E where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate (replace BasisGates.load) ((M.handle q).run s)

theorem machine_elementary (M : QMachine O LI I LE E)
    (h : ∀ q s, QueriesSatisfy IsLowerable ((M.handle q).run s)) :
    ∀ q s, QueriesSatisfy IsElementaryReq (((machine M).handle q).run s) :=
  fun q s => lower_elementary BasisGates.load (fun _ => BasisGates.load_elementary) (h q s)

section Reads

variable {W J : Type} {L R : J → Type}

theorem readPublic_lowerable {a b : ℕ} (e : Fin (a+b) ↪ W) (x : Word a) :
    QueriesSatisfy IsLowerable
      (ReceiverBasisRead.readPublic (OtherL := L) (OtherSpec := R) (b := b) e x) := by
  unfold ReceiverBasisRead.readPublic ReceiverBasisRead.readWord
  apply QueriesSatisfy.bind
  · exact QueriesSatisfy.query (Or.inr ⟨Fin.append x 0, rfl⟩)
  intro _
  apply QueriesSatisfy.bind
  · exact QueriesSatisfy.query trivial
  intro _
  apply QueriesSatisfy.bind
  · exact QueriesSatisfy.query trivial
  intro y
  apply QueriesSatisfy.bind
  · exact QueriesSatisfy.query (Or.inr ⟨y, rfl⟩)
  exact fun _ => .pure _

end Reads

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] [Nonempty P.OutSeed]
  [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}]

def controller (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : QromOT.BatchOT.CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P) :
    IdealAdv P sid (Control P) (Return P) (Lend P) where
  Reg k := (CertifiedSimBudget.controller sid encS keyS cfg H).Reg k
  machine k C := machine ((CertifiedSimBudget.controller sid encS keyS cfg H).machine k C)

def simulator (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : QromOT.BatchOT.CorruptSender.SimConfig P) (H : Receiver.Rows.RowHiding P)
    {AQ AR : Type} {LA : ℕ → AQ → Type} (A : RealAdv P sid AQ AR LA) :
    IdealAdv P sid AQ AR LA :=
  AuthenticatedAbsorb.compSim A (controller sid encS keyS cfg H)

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]
  [Nonempty P.OutSeed] [Nonempty P.Salt] [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}] in
theorem honest_physical (sid : Sid) (C : Finset (Fin 2))
    (q : ReceiverPhysicalTrigger.Read P ⊕ OTBackdoor) :
    QueriesSatisfy IsLowerable (AuthenticatedHonest.physical sid C q) := by
  rcases q with ⟨g,x⟩ | b
  · unfold AuthenticatedHonest.physical ReceiverBasisRead.readWord
    apply (OracleComp.queriesSatisfy_map_iff _ _).mpr
    apply QueriesSatisfy.bind
    · exact .query (Or.inr ⟨_,rfl⟩)
    intro _
    apply QueriesSatisfy.bind
    · exact .query trivial
    intro _
    apply QueriesSatisfy.bind
    · exact .query trivial
    intro y
    apply QueriesSatisfy.bind
    · exact .query (Or.inr ⟨y,rfl⟩)
    exact fun _ => .pure _
  · unfold AuthenticatedHonest.physical
    apply QueriesSatisfy.bind
    · exact .query trivial
    exact fun _ => .pure _

omit [DecidableEq Sid] in
theorem honest (sid : Sid) (encS : ProbComp P.EncCoins) (H : Receiver.Rows.RowHiding P)
    (k : ℕ) (C : Finset (Fin 2)) (q : Control P) (s : ((AuthenticatedHonest.simulator sid encS H).machine k C).State) :
    QueriesSatisfy IsLowerable (((AuthenticatedHonest.simulator sid encS H).machine k C).handle q |>.run s) := by
  rcases q with j | q
  · exact .pure _
  · apply (OracleComp.queriesSatisfy_map_iff _ _).mpr
    apply satisfies_simulate (p := fun _ => True) (fun _ => trivial) (AuthenticatedHonest.physical sid C)
    · exact fun q _ => honest_physical sid C q
    · exact (OracleComp.IsCostBounded.of_forall_cost_eq_zero (fun _ => rfl) _).of_le (by simp)

end QromOT.BatchOT.Global.CertifiedSimLowerController
