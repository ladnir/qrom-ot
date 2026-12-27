import QromOT.Security.FiatShamir.FSSeededOracles
import QromOT.Grouped.Oracle

/-! # One seeded polynomial per purpose for the local grouped table

The local table of a grouped session is the dependent table
`(x : Σ d, S.Input d) → S.Answer x.1` over the twelve purposes. The seeded family draws one
polynomial hash per purpose, `(h d).hash : (h d).Seed k → S.Input d → S.Answer d`, each with `k`
coefficients per field component, and reads the table at `⟨d, i⟩` as the hash of purpose `d` at `i`.

* Choice of family. One hash per purpose, rather than one hash over a common padded address word,
  keeps every input and answer type at its own size: a word program evaluates the purpose-`d` hash
  as one polynomial of degree `< k` over the field of component `i` at the encoding `enc i x`,
  followed by the additive projection `out i` and the digest bijection. The family is parametric
  in `h : Hashes S`, so an efficient concrete hash (polynomial-size fields and encodings) can be
  supplied later; `exists_hashes` only shows existence.
* `fools`: a seed of `k` coefficients per component fools every function of at most `k` table
  entries exactly (`FS.Seeded.fools_sigma`, the purposes being independent components).
* `Replaces H F`: the output law of the table-indexed experiment `F` is unchanged when the
  uniform table is replaced by `H c` for a uniform seed `c`. It passes through any surrounding
  sampling (`Replaces.bind`) and holds for every table-local closed program within its budget
  (`Replaces.closed`, from `FS.Seeded.seeded_run_dep`), which is the quantum caller model:
  coherent table queries by the caller and classical reads by honest parties.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT.Grouped.Shape FS.Seeded
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

variable {P : Params} (S : Shape P)

instance answerFinite (d : Purpose) : Fintype (S.Answer d) := by
  cases d <;> simp only [Answer] <;> infer_instance

/-- One polynomial hash per purpose. -/
abbrev Hashes := (d : Purpose) → PolyHash (S.Input d) (S.Answer d)

variable {S}

/-- A seed of `k` coefficients per field component, for every purpose. -/
abbrev Seed (h : Hashes S) (k : ℕ) := (d : Purpose) → (h d).Seed k

/-- The seeded local table. -/
def table (h : Hashes S) {k : ℕ} (c : Seed h k) : S.Table :=
  sigmaFamily (fun d => (h d).hash) c

theorem table_apply (h : Hashes S) {k : ℕ} (c : Seed h k) (x : S.Address) :
    table h c x = (h x.1).hash (c x.1) x.2 := rfl

variable (S) in
/-- Existence for finite parameters. A work bound needs efficient fields and encodings. -/
theorem exists_hashes (hn : ∀ d, Nonempty (S.Answer d)) : Nonempty (Hashes S) :=
  ⟨fun d => have := hn d; Classical.choice (PolyHash.nonempty _ _)⟩

/-- **The seeded table with `k` coefficients fools every function of `k` entries.** -/
theorem fools (h : Hashes S) (k : ℕ) :
    FoolsLocal (Val := S.Value) k (table h (k := k)) := by
  classical
  have ne (d : Purpose) : Nonempty (S.Answer d) := ⟨(h d).digest fun _ => 0⟩
  intro s hs f hf
  have e := fools_sigma (α := S.Input) (β := S.Answer) (D := fun d => (h d).Seed k)
    (fun d => (h d).independent k) s hs f hf
  convert e using 2
  · rfl
  · congr 1
    exact Subsingleton.elim _ _

/-! ### Replacing the uniform table inside an experiment -/

section Replace
variable {Tab D α : Type} [Fintype Tab] [Nonempty Tab] [Fintype D] [Nonempty D]

/-- The experiment `F` has the same output law on the seeded table `H c`, for a uniform seed `c`,
as on a uniform table. -/
def Replaces (H : D → Tab) (F : Tab → PMF α) : Prop :=
  (𝒰 D).bind (fun c => F (H c)) = (𝒰 Tab).bind F

/-- Sampling that does not depend on the table may surround the replaced experiment. -/
theorem Replaces.bind {H : D → Tab} {β : Type} (p : PMF β) {g : β → Tab → PMF α}
    (h : ∀ b, Replaces H (g b)) : Replaces H (fun T => p.bind fun b => g b T) := by
  unfold Replaces at *
  rw [PMF.bind_comm, PMF.bind_comm (𝒰 Tab)]
  exact congrArg _ (funext h)

theorem Replaces.congr {H : D → Tab} {F G : Tab → PMF α} (h : Replaces H F) (e : ∀ T, F T = G T) :
    Replaces H G := by
  rwa [show G = F from funext fun T => (e T).symm]

open Cslib.Quantum.TableRegister Cslib.Crypto.Protocols.UC.Quantum.OracleHistory in
/-- **A table-local closed program is replaced exactly** by a family fooling functions of twice
its number of table queries and reads, from every initial state entangled with a reference. The
caller is quantum: its table queries act coherently on its own wires. -/
theorem Replaces.closed {X : Type} [Fintype X] [DecidableEq X] {Val : X → Type}
    [∀ x, Fintype (Val x)] [∀ x, DecidableEq (Val x)] [∀ x, Nonempty (Val x)]
    {W Ref β : Type} [Wires W] [Fintype Ref] [DecidableEq Ref] [Fintype β] {q : ℕ}
    {p : Table Val → ProbOracleComp (ClosedPorts W) β} (hp : TableLocal (Val := Val) Ref q p)
    {H : D → Table Val} (ind : FoolsLocal (2 * q) H) (ρ : DeviceState (Wires.card W) Ref Unit) :
    Replaces H (fun T => (ProbOracleComp.runWith (closedHandler W) (p T) ρ).map Prod.fst) := by
  have e := seeded_run_dep hp ind ρ
  rw [ProbComp.eval_uniform, ProbComp.eval_uniform] at e
  exact e

end Replace

end QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
