import QromOT.Efficiency.Simulator.Read

/-! # Stamping the simulator imports commutes with elementary device lowering -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.SimQPT

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside Stamped Caller)
open BasisGates CertifiedSimLower

variable {W J I Q : Type} {K R : J → Type} {L B : Q → Type}
  (A : Set (Caller I))

abbrev SourcePorts := QPorts W (Sum.elim K (Inside A L)) (R ⊕ₒ Inside A B)
abbrev TargetPorts := QPorts W (Sum.elim K (Stamped I L)) (R ⊕ₒ Stamped I B)

private theorem stamp_emit {n : ℕ} (e : Fin n ↪ W) (ls : List (Fin n)) :
    ProbOracleComp.simulate (Quantum.GlobalPort.stamp (K := K) (R := R) (L := L) (B := B) A)
      (emit e ls : ProbOracleComp (SourcePorts (K := K) (R := R) (L := L) (B := B) A) Unit) =
      (emit e ls : ProbOracleComp (TargetPorts (I := I) (K := K) (R := R) (L := L) (B := B)) Unit) := by
  induction ls with
  | nil => simp [emit]
  | cons a ls ih =>
    simp only [emit, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, Quantum.GlobalPort.stamp, Quantum.GlobalPort.onRight, ih]

theorem stamp_replace {α : Type}
    (prog : ProbOracleComp (SourcePorts (W := W) (K := K) (R := R) (L := L) (B := B) A) α) :
    ProbOracleComp.simulate (Quantum.GlobalPort.stamp (K := K) (R := R) (L := L) (B := B) A)
      (ProbOracleComp.simulate (replace load) prog) =
      ProbOracleComp.simulate (replace load)
        (ProbOracleComp.simulate (Quantum.GlobalPort.stamp (K := K) (R := R) (L := L) (B := B) A) prog) := by
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  congr 1
  funext q
  rcases q with ⟨n,e,op⟩ | ⟨q | q,e⟩
  · cases op with
    | measure => rfl
    | unitary g =>
      simp only [Quantum.GlobalPort.stamp, Quantum.GlobalPort.onRight, ProbOracleComp.simulate_query, replace]
      split
      · exact stamp_emit A e _
      · rfl
  · rfl
  · rfl

end QromOT.BatchOT.Global.SimQPT
