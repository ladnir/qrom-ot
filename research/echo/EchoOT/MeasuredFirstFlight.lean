module

public import EchoOT.DomainQuery
public import EchoOT.ProofInterface
public import EchoOT.KeyDensity

/-!
# Marking the address output of a joint-domain prefix

Condition on the independent proof oracle. Its entries and the public setup determine
the local operations of the reduced prefix. The MR19 query gate remains live. The final
classical label is a deterministic copy of the recorded address flight, so introducing
this label preserves the probability of every prefix event.
-/

@[expose] public section
namespace EchoOT.MeasuredFirstFlight

open ReceiverPrefix MeasuredQueries DomainQuery Finset
open scoped BigOperators Classical
variable {q N n w : ℕ} [Fact q.Prime] {A V Z T : Type} [Fintype A] [Fintype Z] [Fintype T]

/-- Emit one determined label at the end of an already measured prefix. -/
noncomputable def mark {W L : Type} [Fintype W] [Fintype L] [DecidableEq L] (label : L) :
    EuclideanSpace ℂ W →ₗᵢ[ℂ] EuclideanSpace ℂ (L × W) where
  toFun ψ := WithLp.toLp 2 fun (j,u) => if j = label then ψ u else 0
  map_add' ψ φ := by ext ⟨j,u⟩; by_cases h : j = label <;> simp [h]
  map_smul' a ψ := by ext ⟨j,u⟩; by_cases h : j = label <;> simp [h]
  norm_map' ψ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    change (∑ j : L, ∑ u : W, ‖if j = label then ψ u else 0‖ ^ 2) = _
    simp [apply_ite norm, ite_pow, sum_ite_irrel]

theorem residual_mark {W L : Type} [Fintype W] [Fintype L] [DecidableEq L] (j l : L)
    (ψ : EuclideanSpace ℂ W) :
    ClassicalPort.residual j (mark l ψ) = if j = l then ψ else 0 := by
  ext u
  by_cases h : j = l <;> simp [ClassicalPort.residual_apply,mark,h]

variable (pre : ProofInterface.Prefix (Key q N) A V Z T w)
    (first : T → FirstFlight q N) (proofTable : A → V)

def mr : Key q N ⊕ A → Option (Key q N) := Sum.elim some (fun _ => none)
def independent (k : Key q N ⊕ A) : BitVec w :=
  k.elim (fun _ => 0) (pre.proof ∘ proofTable)

noncomputable def reduced : Prefix q N w (DomainQuery.Logical (Key q N ⊕ A) Z w) T := by
  classical
  exact ⟨lower (0 : Key q N) mr (independent pre proofTable) pre.schedule, fun t => mark (first t)⟩

theorem queries_reduced :
    queries (reduced pre first proofTable).schedule = queries pre.schedule := by
  simp [reduced, Prefix.schedule, queries, queries_lower]

theorem table_eq (H : Table q N) :
    DomainQuery.table mr (independent pre proofTable) (pre.mr ∘ H) =
    ProofInterface.Tables.encode (H,proofTable) pre.mr pre.proof := by
  funext k
  cases k <;> rfl

noncomputable def initial := attach (w := w) (0 : Key q N) (scale w) pre.state

theorem initial_unit : ‖initial pre‖ = 1 := by rw [initial,norm_attach,pre.normalized]

theorem branch_eq (H : Table q N) (t : T) (o : FirstFlight q N) :
    (reduced pre first proofTable).branch pre.mr (initial pre) H (t,o) =
      if o = first t then attach (w := w) (0 : Key q N) (scale w) (pre.branch (H,proofTable) t) else 0 := by
  classical
  unfold Prefix.branch Prefix.schedule reduced
  simp only [branch, initial, branch_lower, residual_mark, table_eq]
  rfl

theorem badMass_eq (matrix : Setup q N n) (H : Table q N) (δ : ℚ) :
    (reduced pre first proofTable).badMass pre.mr (initial pre) H matrix δ =
    ∑ t, if badFlight matrix H δ (first t) then ‖pre.branch (H,proofTable) t‖ ^ 2 else 0 := by
  classical
  unfold Prefix.badMass
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  rw [sum_eq_single (first t)]
  · simp [branch_eq,norm_attach]
  · intro o _ other
    simp [branch_eq,other]
  · simp

end EchoOT.MeasuredFirstFlight
