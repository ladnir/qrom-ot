import EchoOT.BatchOT.Global.AuthenticatedAbsorb
import CslibFrontier.Crypto.Protocols.UC.Quantum.Potential
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount

/-! # Direct setup calls under authenticated absorption

Charge a direct setup call according to its request, regardless of its origin.
An environment pays the advertised budget for each adversary activation.
A party activation costs zero here since its internal accesses are accounted
for by the protocol reduction. This measure does not bound gate count.
-/

noncomputable section
namespace EchoOT.BatchOT.Global.AuthenticatedAbsorb

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort
open OracleComp (IsCostBounded IsCostBoundedPot)

private theorem port_sim {J J' V α : Type} {K R : J → Type} {K' R' : J' → Type}
    {c : J → ℕ} {d : J' → ℕ}
    {F : (q : QOp V ⊕ (Σ i, K i ↪ V)) →
      ProbOracleComp (QPorts V K' R') (QPorts V K R q)}
    {Y : ProbOracleComp (QPorts V K R) α} {b : ℕ}
    (h : IsCostBounded (portCost c) Y b)
    (hf : ∀ q, IsCostBounded (portCost d) (F q)
      (portCost (WZ := V) (LE := K) c (.inr q))) :
    IsCostBounded (portCost d) (ProbOracleComp.simulate F Y) b := by
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine h.interpret fun q => ?_
  cases q with
  | inl k =>
    change IsCostBounded _ (ProbOracleComp.sample (ProbComp.unifFin k)) 0
    rw [ProbOracleComp.sample_eq_liftLeft, ProbComp.unifFin, OracleComp.liftLeft_query]
    exact IsCostBounded.query (cost := portCost d) (.inl k)
  | inr q => exact hf q

variable {I Q : Type} {B : Q → Type} {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}
  {In Out NQ NR AQ AR : Type} {LG : ℕ → Q → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}

def direct {X J : Type} (c : Q → ℕ) : J ⊕ (X × Q) → ℕ
  | .inr (_,q) => c q
  | _ => 0

def includingAdv {X J : Type} (c : Q → ℕ) (a : AQ → ℕ) : (J ⊕ AQ) ⊕ (X × Q) → ℕ
  | .inl (.inr q) => a q
  | .inr (_,q) => c q
  | _ => 0

/-- Linking charges the environment's direct calls and every activation of A. -/
theorem joint_cost
    (A : Adv (D := D) (owner := owner) (In := In) (Out := Out) (NQ := NQ) (NR := NR)
      (AQ := AQ) (AR := AR) (LG := LG) (B := B) (LP := LP) (LN := LN) (LA := LA))
    (C : Finset (Fin n)) (Z : Env (D := D) (owner := owner) (In := In) (Out := Out)
      (AQ := AQ) (AR := AR) (LG := LG) (B := B) (LP := LP) (LA := LA) C) (k : ℕ) (z : List Bool)
    (c : Q → ℕ) (a : AQ → ℕ) {b : ℕ}
    (hA : ∀ q s, IsCostBounded (portCost (direct c)) (((A.machine k C).handle q).run s) (a q))
    (hZ : IsCostBounded (portCost (includingAdv c a)) (Z k z) b) :
    IsCostBounded (portCost (direct c)) (joint A C Z k z) b := by
  let M := outer A C k
  have hz : IsCostBounded (portCost (includingAdv c a))
      (Quantum.GlobalPort.bindEnv (LG := LG) (B := B) (outside D owner C) Z k z) b := by
    apply port_sim hZ
    rintro (op | ⟨(j | i) | r, e⟩) <;> exact IsCostBounded.query _
  apply QMachine.isCostBounded_host_link_of_pot M (Z.Reg k) (fun _ => 0) 0
    (fun _ => le_rfl) _ hz
  intro q s
  simp only [Nat.add_zero]
  suffices h : IsCostBounded (portCost (direct c)) ((M.handle q).run s) (includingAdv c a q) by
    simpa only [Nat.zero_add] using (IsCostBoundedPot.of_isCostBounded (m := 0)
      (Φ := fun _ => 0) h (fun _ => le_rfl))
  rcases q with (p | i) | g
  · unfold M outer
    rw [QMachine.gLiftAdversary_handle_party]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)
  · unfold M outer
    rw [QMachine.gLiftAdversary_handle_adv]
    have ha : IsCostBounded (portCost (direct c))
        ((((Quantum.GlobalPort.routeAccess A) k C).handle i).run s) (a i) := by
      apply port_sim (hA i s)
      rintro (op | ⟨j | r, e⟩) <;> exact IsCostBounded.query _
    apply port_sim ha
    rintro (op | ⟨j | r, e⟩) <;> exact IsCostBounded.query _
  · unfold M outer
    rw [QMachine.gLiftAdversary_handle_setup]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (IsCostBounded.query _)

end EchoOT.BatchOT.Global.AuthenticatedAbsorb
