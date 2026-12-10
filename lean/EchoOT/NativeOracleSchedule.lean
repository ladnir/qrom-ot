module

public import EchoOT.CircuitSchedule
public import EchoOT.DomainQuery
public import EchoOT.ProofDomains

/-!
# Physical oracle addresses in the single-OT reductions

A native query can be in superposition over MR19, proof and padding addresses. On
padding addresses its physical answer is zero. A schedule over the two active domains
implements that query with one coherent call and restores its ancillary register.
-/
public section
namespace EchoOT.NativeOracleSchedule
open MeasuredQueries DomainQuery LocalUC
variable {Z : Type} [Fintype Z]
section Domains
variable {K Q V Pad : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
  [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
variable (L : ProofDomains.Family K Q V Pad) (n : ℕ)

def address (a : L.oracle.Address n) : Option (K n ⊕ Q n) :=
  match (L n).label a with
  | .inl k => some (.inl k)
  | .inr (.inl q) => some (.inr q)
  | .inr (.inr _) => none

def mr := (L n).encodeMR.trans (CircuitSchedule.responseEquiv _).toEmbedding
def proof := (L n).encodeProof.trans (CircuitSchedule.responseEquiv _).toEmbedding

def native (H : L.oracle.Table n) : L.oracle.Address n → BitVec (L n).answerWidth :=
  fun a => CircuitSchedule.responseEquiv _ (L.oracle.encode n a (H a))

omit [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)] in
private theorem encode_cast {l l' : ProofDomains.Label (K n) (Q n) (Pad n)}
    (h : l = l') (y : ProofDomains.Answer (V n) l) :
    (L n).encodeLabel l' (cast (congrArg (ProofDomains.Answer (V n)) h) y) =
      (L n).encodeLabel l y := by cases h; rfl

theorem table_eq (H : L.oracle.Table n) :
    DomainQuery.table (address L n) (fun _ => 0)
      (ProofInterface.Tables.encode (L.tables n H) (mr L n) (proof L n)) = native L n H := by
  funext a
  obtain ⟨t, rfl⟩ := (L n).label.symm.surjective a
  rcases t with k | q | pad
  · simp only [DomainQuery.table, address, Equiv.apply_symm_apply, ProofInterface.Tables.encode,
      Sum.elim_inl, Function.comp_apply]
    rw [L.mr_table_apply]
    unfold native mr ProofDomains.Family.mrAnswer ProofDomains.Family.mrAddress
    apply congrArg (CircuitSchedule.responseEquiv _)
    exact encode_cast L n ((L n).label.apply_symm_apply (.inl k)) (H ((L n).label.symm (.inl k)))
  · simp only [DomainQuery.table, address, Equiv.apply_symm_apply, ProofInterface.Tables.encode,
      Sum.elim_inr, Function.comp_apply]
    rw [L.proof_table_apply]
    unfold native proof ProofDomains.Family.proofAnswer ProofDomains.Family.proofAddress
    apply congrArg (CircuitSchedule.responseEquiv _)
    exact encode_cast L n ((L n).label.apply_symm_apply (.inr (.inl q))) (H ((L n).label.symm (.inr (.inl q))))
  · simp only [DomainQuery.table, address, Equiv.apply_symm_apply]
    unfold native
    change _ = CircuitSchedule.responseEquiv _ ((L n).encodeLabel ((L n).label ((L n).label.symm (.inr (.inr pad)))) (H ((L n).label.symm (.inr (.inr pad)))))
    rw [← encode_cast L n ((L n).label.apply_symm_apply (.inr (.inr pad)))]
    apply (CircuitSchedule.responseEquiv _).symm.injective
    rw [Equiv.symm_apply_apply]
    funext j
    change (0 : BitVec (L n).answerWidth).getLsbD j = false
    simp

variable [∀ n, DecidableEq (K n)] [∀ n, DecidableEq (Q n)] [∀ n, Fintype (Q n)]

theorem branch_domains {T : Type} [Fintype T]
    (s : Schedule (L.oracle.Address n) (L n).answerWidth Z T)
    (k : K n) (H : L.oracle.Table n) (v : Hybrid.Registers (L.oracle.Address n) (L n).answerWidth Z)
    (t : T) :
    branch (ProofInterface.Tables.encode (L.tables n H) (mr L n) (proof L n))
        (attach (.inl k : K n ⊕ Q n) (scale (L n).answerWidth) v)
        (lower (.inl k : K n ⊕ Q n) (address L n) (fun _ => 0) s) t =
      attach (.inl k : K n ⊕ Q n) (scale (L n).answerWidth) (branch (native L n H) v s t) := by
  rw [branch_lower, table_eq]
end Domains
end EchoOT.NativeOracleSchedule
