module

public import EchoOT.SenderMachine
public import EchoOT.ProofDomains
import all EchoOT.SenderMachine
import all EchoOT.Execution

/-!
# Sender simulator on the native session and ideal OT ports

Each simulator instruction has a concrete effect on the dependent local-oracle table
or on the statically corrupted sender's port of the pinned ideal machine.
-/
public section
namespace EchoOT.SenderMachine.Native

open Cslib LocalUC
variable {K A V Pad : Nat → Type} (L : ProofDomains.Family K A V Pad)
variable [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]

theorem write_tables (n : ℕ) [DecidableEq (K n)] (H : L.oracle.Table n) (k v : K n) :
    L.tables n (L.oracle.write n H (L.mrAddress n k) ((L.mrAnswer n k).symm v)) =
      (Function.update (L.tables n H).1 k v, (L.tables n H).2) := by
  apply Prod.ext
  · funext j
    simp only [L.mr_table_apply]
    by_cases eq : j = k
    · subst j
      simp
    · have ne : L.mrAddress n j ≠ L.mrAddress n k := fun h =>
        eq (Sum.inl.inj ((L n).label.symm.injective h))
      rw [Oracle.write_other _ _ _ _ _ ne, Function.update_of_ne eq, ← L.mr_table_apply]
  · exact L.mr_write_preserves_proof n H k _

variable (n : ℕ) {M X : Type}

abbrev Result (M X : Type) := X × L.oracle.Table n × Ideal.State M

def run (H : L.oracle.Table n) (i : Ideal.State M) :
    Program (K n) (A n) (V n) M X → ProbOracleComp OracleSpec.empty (Result L n M X)
  | .done x => pure (x,H,i)
  | .status next => do
    let (reply,j) ← Execution.native (Ideal.functionality M).toProtocol n {0} i (.network .status)
    let r := match reply with
      | .network r => r
      | .party _ => .waiting
    run H j (next r)
  | .write a v next => run (L.oracle.write n H (L.mrAddress n a) ((L.mrAnswer n a).symm v)) i next
  | .verify check next => run H i (next ((L.readProgram n check).run H))
  | .offer l r next => do
    let (_,j) ← Execution.native (Ideal.functionality M).toProtocol n {0} i (.corruptParty 0 (.offer l r))
    run H j next
  | .abort next => do
    let (_,j) ← Execution.native (Ideal.functionality M).toProtocol n {0} i (.corruptParty 0 .abort)
    run H j next
  | .release next => do
    let (_,j) ← Execution.native (Ideal.functionality M).toProtocol n {0} i (.network .release)
    run H j next

def project : Result L n M X → X × ProofInterface.Tables (K n) (A n) (V n) × Ideal.State M :=
  fun (x,G,i) => (x,L.tables n G,i)

/-- Every native result projects to the typed machine's result, retained table and ideal state. -/
theorem run_projects [DecidableEq (K n)] [DecidableEq (A n)] (H : L.oracle.Table n) (i : Ideal.State M)
    (p : Program (K n) (A n) (V n) M X) :
    project L n <$> run L n H i p = pure (p.run (L.tables n H) i) := by
  induction p generalizing H i with
  | done x => rfl
  | write a v next ih =>
    rw [run, ih, Program.run, write_tables]
  | verify c next ih =>
    rw [run, L.readProgram_run, ih, Program.run]
  | status next ih =>
    rw [run, Execution.native_ideal_step]
    simp only [Execution.ideal, Execution.route, Program.run]
    exact ih _ _ _
  | offer l r next ih =>
    rw [run, Execution.native_ideal_step]
    generalize e : Ideal.inputStep 0 (.offer l r) i = pair
    obtain ⟨reply,j⟩ := pair
    simp [Execution.ideal, Execution.route, Program.run, e]
    exact ih H j
  | abort next ih =>
    rw [run, Execution.native_ideal_step]
    generalize e : Ideal.inputStep 0 .abort i = pair
    obtain ⟨reply,j⟩ := pair
    simp [Execution.ideal, Execution.route, Program.run, e]
    exact ih H j
  | release next ih =>
    rw [run, Execution.native_ideal_step]
    simp only [Execution.ideal, Execution.route, Program.run]
    exact ih _ _

end EchoOT.SenderMachine.Native
