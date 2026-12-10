module

public import EchoOT.HonestSimulationCrypto
import all EchoOT.DomainQuery
import all EchoOT.Hybrid
import all EchoOT.Real

/-!
# Completeness on the actual honest confirmation

For a fixed orientation, the observer reads the opposite address and then
the other address. It uses the replies to construct the sender's true
request. The charged schedule does not receive the private random table.
-/

public section

namespace EchoOT.HonestSimulation.Completeness

open Finset Cslib.Quantum ProofInterface
open scoped BigOperators Classical

variable {K Q V : Type} {w : ℕ}
variable [Fintype K] [DecidableEq K] [Fintype Q]

abbrev Basis (K Q : Type) (w : ℕ) := MeasuredQueries.Basis (K ⊕ Q) w Unit
abbrev History (K Q : Type) (w : ℕ) := (Unit × Basis K Q w) × Basis K Q w

@[expose] noncomputable def basis (l : Basis K Q w) :
    EuclideanSpace ℂ (Basis K Q w) := WithLp.toLp 2 fun x => if x = l then 1 else 0

theorem norm_basis (l : Basis K Q w) : ‖basis l‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ x, ‖if x = l then (1 : ℂ) else 0‖ ^ 2) = (1 : ℝ) ^ 2
  simp [apply_ite norm, ite_pow]

@[expose] noncomputable def readBasis :
    EuclideanSpace ℂ (Basis K Q w) →ₗᵢ[ℂ] EuclideanSpace ℂ (Basis K Q w × Basis K Q w) where
  toFun ψ := WithLp.toLp 2 fun (o,x) => if o = x then ψ x else 0
  map_add' ψ φ := by ext ⟨o,x⟩; by_cases h : o = x <;> simp [h]
  map_smul' a ψ := by ext ⟨o,x⟩; by_cases h : o = x <;> simp [h]
  norm_map' ψ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_prod_type]
    change (∑ o : Basis K Q w, ∑ x : Basis K Q w, ‖if o = x then ψ x else 0‖ ^ 2) = _
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by simp [apply_ite norm, ite_pow]

private theorem readBasis_exact (o x : Basis K Q w) :
    ClassicalPort.residual o (readBasis (basis x)) = if o = x then basis x else 0 := by
  ext z
  by_cases eq : o = x
  · subst o
    by_cases hz : z = x <;> simp [readBasis, basis, hz, eq_comm]
  · by_cases hz : z = x
    · simp [readBasis, basis, hz, eq]
    · simp [readBasis, basis, hz, eq]

private theorem perm_basis (e : Equiv.Perm (Basis K Q w)) (x : Basis K Q w) :
    DomainQuery.reindex e (basis x) = basis (e x) := by
  ext z
  change basis x (e.symm z) = basis (e x) z
  have h : e.symm z = x ↔ z = e x := e.symm_apply_eq
  simp [basis, h]

private theorem query_basis (H : K ⊕ Q → BitVec w) (a : K ⊕ Q) (y : BitVec w) :
    Hybrid.queryGate H (basis ((a,y),())) = basis ((a, y ^^^ H a),()) := by
  change DomainQuery.reindex ((GlobalOracle.basisPermutation H).prodCongr (Equiv.refl Unit)) _ = _
  rw [perm_basis]
  rfl

@[expose] def emptyAt (a : K) : Basis K Q w := ((.inl a,0#w),())

@[expose] def answeredAt (a : K) (v : BitVec w) : Basis K Q w := ((.inl a,v),())

@[expose] noncomputable def readTwice (next : BitVec w → K) :
    MeasuredQueries.Schedule (K ⊕ Q) w Unit (History K Q w) :=
  .slot (.slot .start (fun _ => LinearIsometry.id) (fun _ => readBasis))
    (fun h => DomainQuery.reindex (Equiv.swap h.2 (emptyAt (next h.2.1.2)))) (fun _ => readBasis)

theorem readTwice_queries (next : BitVec w → K) : MeasuredQueries.queries (readTwice (Q := Q) next) = 2 := rfl

theorem readTwice_branch (H : K ⊕ Q → BitVec w) (a : K) (next : BitVec w → K)
    (h : History K Q w) :
    let u := answeredAt a (H (.inl a))
    let j := next (H (.inl a))
    let v := answeredAt j (H (.inl j))
    MeasuredQueries.branch H (basis (emptyAt a)) (readTwice next) h =
      if h = (((),u),v) then basis v else 0 := by
  obtain ⟨⟨⟨⟩,c⟩,d⟩ := h
  let u : Basis K Q w := answeredAt a (H (.inl a))
  let j := next (H (.inl a))
  let v : Basis K Q w := answeredAt j (H (.inl j))
  have q_zero (k : K) : Hybrid.queryGate H (basis ((.inl k,0#w),())) =
      basis (answeredAt k (H (.inl k))) := by
    simpa only [BitVec.zero_xor, answeredAt] using query_basis H (.inl k) (0#w)
  change ClassicalPort.residual d (readBasis (Hybrid.queryGate H
    (DomainQuery.reindex (Equiv.swap c (emptyAt (next c.1.2)))
      (ClassicalPort.residual c (readBasis (Hybrid.queryGate H (basis ((.inl a,0#w),())))))))) =
      if (((),c),d) = (((),u),v) then basis v else 0
  rw [q_zero]
  change ClassicalPort.residual d (readBasis (Hybrid.queryGate H
    (DomainQuery.reindex (Equiv.swap c (emptyAt (next c.1.2)))
      (ClassicalPort.residual c (readBasis (basis u)))))) = _
  rw [readBasis_exact]
  by_cases hc : c = u
  · subst c
    rw [ite_eq_left rfl, perm_basis, Equiv.swap_apply_left]
    change ClassicalPort.residual d (readBasis (Hybrid.queryGate H (basis ((.inl j,0#w),())))) =
      if (((),u),d) = (((),u),v) then basis v else 0
    rw [q_zero, readBasis_exact]
    simp only [Prod.mk.injEq, true_and]
    rfl
  · rw [ite_eq_right hc, map_zero, map_zero, map_zero, map_zero]
    simp [hc]

section Test

variable [AddCommGroup K] {P : Real.Primitives K}
variable (key opposite : K) (b : Bool) (challenge : P.Challenge)
  (coins : Real.Branches P.ChallengeCoins)

/-- The two recorded oracle replies suffice for the actual common opening. -/
@[expose] def request (atOpposite atChosen : K) :
    Option (TrueRequest (relation P)) :=
  let chosen := key - atOpposite
  if chosen = opposite then none else
    let address := SenderLWE.label b chosen opposite
    let keys := SenderLWE.label b key (opposite + atChosen)
    let c := fun j => P.encC (keys j) challenge (coins j)
    some ⟨((address, keys, c), (challenge, coins)), fun _ => rfl⟩

variable (mr : K ↪ BitVec w) (proof : V ↪ BitVec w) (decode : BitVec w → K)

@[expose] noncomputable def test :
    CompletenessTest K Q V (Statement P) (Witness P) Unit (History K Q w) w (relation P) where
  pre := {
    mr := mr
    proof := proof
    schedule := readTwice (fun v => key - decode v)
    state := basis (emptyAt opposite)
    normalized := norm_basis _ }
  select := fun h => request key opposite b challenge coins (decode h.1.2.1.2) (decode h.2.1.2)

theorem test_queries :
    MeasuredQueries.queries (test (Q := Q) key opposite b challenge coins mr proof decode).pre.schedule = 2 :=
  readTwice_queries (Q := Q) (fun v => key - decode v)

variable [DecidableEq Q] [Fintype V] [Nonempty V] [Fintype P.ProofCoins]
variable {SC : Type}
variable (S : Scheme Q V (Statement P) (Witness P) P.Proof P.ProofCoins SC)

@[expose] def actualRequest (H : K → K) :
    Option (TrueRequest (relation P)) :=
  request key opposite b challenge coins (H opposite) (H (key - H opposite))

@[expose] def rejects (H : Tables K Q V) (tape : P.ProofCoins) : Bool :=
  match actualRequest key opposite b challenge coins H.1 with
  | none => false
  | some r => !((S.verify r.val.1 ((S.prove r.val.1 r.val.2 tape).run H.2).1).run H.2).1

omit [Nonempty V] in
theorem test_error_eq (decode_encode : ∀ k, decode (mr k) = k) :
    Experiment.completenessError S (test (Q := Q) key opposite b challenge coins mr proof decode).pre
      (test (Q := Q) key opposite b challenge coins mr proof decode).select =
    average S.proverTape (fun tape => 𝔼 H : Tables K Q V,
      if rejects key opposite b challenge coins S H tape then (1 : ℝ) else 0) := by
  unfold Experiment.completenessError Experiment.score
  congr 1
  funext tape
  apply expect_congr rfl
  intro H _
  let G := test (Q := Q) key opposite b challenge coins mr proof decode
  let h : History K Q w := (((),answeredAt opposite (mr (H.1 opposite))),
    answeredAt (key - H.1 opposite) (mr (H.1 (key - H.1 opposite))))
  have residual (i : History K Q w) :
      G.pre.branch H i = if i = h then basis h.2 else 0 := by
    have eq := readTwice_branch (H.encode mr proof) opposite (fun v => key - decode v) i
    simpa only [Prefix.branch, G, test, Tables.encode, Function.comp_apply,
      Sum.elim_inl, decode_encode, h] using eq
  have selected : G.select h = actualRequest key opposite b challenge coins H.1 := by
    simp only [G, test, h, answeredAt, decode_encode, actualRequest]
  change (test (Q := Q) key opposite b challenge coins mr proof decode).select h = _ at selected
  change ∀ i, (test (Q := Q) key opposite b challenge coins mr proof decode).pre.branch H i = _ at residual
  rw [sum_eq_single h]
  · dsimp only
    rw [selected, residual, ite_eq_left rfl, norm_basis]
    cases e : actualRequest key opposite b challenge coins H.1 with
    | none => simp [rejects, e]
    | some req =>
      unfold rejects
      rw [e]
      cases h : (((S.verify req.val.1 ((S.prove req.val.1 req.val.2 tape).run H.2).1).run H.2).1) <;>
        simp [h]
  · intro i _ other
    dsimp only
    rw [residual, ite_eq_right other]
    split <;> simp
  · simp

omit [Fintype K] [DecidableEq K] [Fintype Q] [Fintype V] [Nonempty V] [Fintype P.ProofCoins] in
theorem reconstructed (H : K → K) (j : Bool) :
    addressesFrom H b key opposite j + H (addressesFrom H b key opposite (!j)) =
      SenderLWE.label b key (opposite + H (key - H opposite)) j := by
  cases b <;> cases j <;> simp [addressesFrom, SenderLWE.label]

omit [Fintype K] [Fintype Q] [Fintype V] [Nonempty V] [Fintype P.ProofCoins] in
theorem rejects_confirmation (H : Tables K Q V)
    (σ : Real.SenderTape (withTables P S H)) :
    let P' := withTables P S H
    let t := addressesFrom H.1 b key opposite
    rejects (P := P) key opposite b σ.challenge σ.challengeCoins S H σ.proofCoins =
      if key - H.1 opposite = opposite then false else
        !(P'.verify t (Real.keys P' t) (Real.challengeCiphertexts P' t σ) (Real.proofFor P' t σ)) := by
  dsimp only
  let P' := withTables P S H
  let t := addressesFrom H.1 b key opposite
  have keys : Real.keys P' t = SenderLWE.label b key (opposite + H.1 (key - H.1 opposite)) :=
    funext (reconstructed key opposite b H.1)
  by_cases eq : key - H.1 opposite = opposite
  · simp [rejects, actualRequest, request, eq]
  · simp only [rejects, actualRequest, request, addressesFrom, eq, ↓reduceIte]
    change (!(P'.verify t (SenderLWE.label b key (opposite + H.1 (key - H.1 opposite)))
      (fun j => P'.encC (SenderLWE.label b key (opposite + H.1 (key - H.1 opposite)) j)
        σ.challenge (σ.challengeCoins j))
      (P'.prove t (SenderLWE.label b key (opposite + H.1 (key - H.1 opposite)))
        (fun j => P'.encC (SenderLWE.label b key (opposite + H.1 (key - H.1 opposite)) j)
          σ.challenge (σ.challengeCoins j))
        σ.challenge σ.challengeCoins σ.proofCoins))) = _
    rw [← keys]
    rfl

variable [Fintype SC]

omit [Nonempty V] in
/-- Completeness bounds the exact failure probability for this fixed
orientation. Admission is for the two-read truthfully generated request. -/
theorem actualReject_le (decode_encode : ∀ k, decode (mr k) = k)
    (tests : Admissible K Q V (Statement P) (Witness P) P.Proof w (relation P))
    {εcmp εsnd εzk : ℝ} (secure : Satisfies (relation P) S tests εcmp εsnd εzk)
    (admitted : tests.completeness (test (Q := Q) key opposite b challenge coins mr proof decode)) :
    (average S.proverTape (fun tape => 𝔼 H : Tables K Q V,
      if rejects key opposite b challenge coins S H tape then (1 : ℝ) else 0)) ≤ εcmp := by
  rw [← test_error_eq key opposite b challenge coins mr proof decode S decode_encode]
  exact secure.completeness _ admitted

end Test

end EchoOT.HonestSimulation.Completeness
