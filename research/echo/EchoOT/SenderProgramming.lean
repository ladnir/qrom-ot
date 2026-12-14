module

public import EchoOT.ProofInterface
public import EchoOT.HiddenPair
public import EchoOT.TableRefresh
public import EchoOT.RefreshDistance
public import EchoOT.Execution
public import Mathlib.Algebra.Order.BigOperators.Expect
import all EchoOT.Execution
import all EchoOT.Network
import all EchoOT.Real

/-!
# Programming the corrupt sender's first flight after a measured choice

The receiver's choice is a function of the measured history. The honest
receiver samples an opposite address `a` and sends `p - H(a)` at the chosen
position. The programmed experiment draws both addresses and an opposite
key independently. It writes only when the choice is present and the two
addresses are distinct. The proof table and the measured residual state
continue through the same suffix after the command.
-/

public section

namespace EchoOT.SenderProgramming

open ProofInterface Cslib.Quantum Finset
open scoped BigOperators Classical NNReal

inductive Flight (K : Type) where
  | waiting
  | abort (choice : Bool)
  | sent (choice : Bool) (addresses : Real.Branches K)

variable {K Q V Z M O : Type} {w : Nat}
variable [Fintype K] [Fintype Q] [Fintype Z] [Fintype M] [Fintype O]

/-- The choice bit in the flight label belongs to the trusted continuation.
The public packet contains only the addresses. The output space may retain
measured transcript labels and the joint residual register. -/
structure Continuation (K Q V Z M O : Type) (w : Nat)
    [Fintype K] [Fintype Q] [Fintype Z] [Fintype O] where
  post : Tables K Q V → M → Flight K → Workspace K Q Z w →ₗᵢ[ℂ] EuclideanSpace ℂ O
  event : Tables K Q V → M → Flight K → Finset O

namespace Continuation

@[expose] noncomputable def accept (tail : Continuation K Q V Z M O w)
    (H : Tables K Q V) (m : M) (packet : Flight K) (ψ : Workspace K Q Z w) : ℝ :=
  measureProb (tail.post H m packet ψ) (tail.event H m packet)

omit [Fintype M] in
theorem accept_bounds (tail : Continuation K Q V Z M O w)
    (H : Tables K Q V) (m : M) (packet : Flight K) (ψ : Workspace K Q Z w) :
    0 ≤ tail.accept H m packet ψ ∧ tail.accept H m packet ψ ≤ ‖ψ‖ ^ 2 := by
  refine ⟨measureProb_nonneg _ _, ?_⟩
  exact (measureProb_le_measureProb_univ _ _).trans_eq (by simp [measureProb_univ])

/-- A measured suffix can use the public packet and prior history, reading
the current oracle through the coherent gate on every call. -/
noncomputable def ofSchedule {U : Type} [Fintype U] (mr : K ↪ BitVec w) (proof : V ↪ BitVec w)
    (schedule : M → Flight K → MeasuredQueries.Schedule (K ⊕ Q) w Z U)
    (event : M → Flight K → U → Finset (MeasuredQueries.Basis (K ⊕ Q) w Z)) :
    Continuation K Q V Z M (U × MeasuredQueries.Basis (K ⊕ Q) w Z) w where
  post := fun H m packet => MeasuredQueries.readout (schedule m packet) (H.encode mr proof)
  event := fun _ m packet => univ.filter (fun uz => uz.2 ∈ event m packet uz.1)

omit [Fintype M] in
theorem ofSchedule_accept {U : Type} [Fintype U] (mr : K ↪ BitVec w) (proof : V ↪ BitVec w)
    (schedule : M → Flight K → MeasuredQueries.Schedule (K ⊕ Q) w Z U)
    (event : M → Flight K → U → Finset (MeasuredQueries.Basis (K ⊕ Q) w Z))
    (H : Tables K Q V) (m : M) (packet : Flight K) (ψ : Workspace K Q Z w) :
    (ofSchedule mr proof schedule event).accept H m packet ψ =
      ∑ u, measureProb (MeasuredQueries.branch (H.encode mr proof) ψ (schedule m packet) u)
        (event m packet u) := by
  unfold ofSchedule accept
  convert MeasuredQueries.readout_event (schedule m packet) (H.encode mr proof) ψ (event m packet) using 1
  congr 1
  ext uz
  simp

end Continuation

variable [AddCommGroup K] [DecidableEq K]

@[expose] def orient (b : Bool) (a t : K) : Real.Branches K :=
  fun j => if j = b then t else a

@[expose] def flight (choice : Option Bool) (a t : K) : Flight K :=
  match choice with
  | none => .waiting
  | some b => if t = a then .abort b else .sent b (orient b a t)

/-- `a` is the opposite address and `t` is the chosen address. The write
values are independent of where the adaptive choice places them. -/
@[expose] def updated (H : Tables K Q V) (p a t u : K) : Tables K Q V :=
  if t = a then H else
    (Function.update (Function.update H.1 t (u - a)) a (p - t), H.2)

omit [Fintype K] [Fintype Q] in
@[simp] theorem updated_proof (H : Tables K Q V) (p a t u : K) : (updated H p a t u).2 = H.2 := by
  by_cases h : t = a <;> simp [updated,h]

omit [Fintype K] [Fintype Q] in
@[simp] theorem updated_at_opposite (H : Tables K Q V) (p a t u : K) (distinct : t ≠ a) :
    (updated H p a t u).1 a = p - t := by simp [updated, distinct]

omit [Fintype K] [Fintype Q] in
@[simp] theorem updated_at_chosen (H : Tables K Q V) (p a t u : K) (distinct : t ≠ a) :
    (updated H p a t u).1 t = u - a := by simp [updated, distinct]

omit [Fintype K] [Fintype Q] in
theorem updated_other (H : Tables K Q V) (p a t u x : K) (ha : x ≠ a) (ht : x ≠ t) :
    (updated H p a t u).1 x = H.1 x := by
  by_cases h : t = a <;> simp [updated, h, ha, ht]

omit [Fintype K] [Fintype Q] in
theorem programmed_keys (H : Tables K Q V) (p a t u : K) (distinct : t ≠ a) (b j : Bool) :
    orient b a t j + (updated H p a t u).1 (orient b a t (!j)) = if j = b then p else u := by
  cases b <;> cases j <;> simp [orient, distinct]

section Reindex

private theorem mean_lookup (a : K) (f : (K → K) → K → ℝ) :
    (𝔼 H : K → K, f H (H a)) = 𝔼 H : K → K, 𝔼 v : K, f (Function.update H a v) v := by
  have law : (𝔼 x : (K → K) × K, f x.1 (x.1 a)) =
      𝔼 x : (K → K) × K, f (Function.update x.1 a x.2) x.2 := by
    apply Fintype.expect_equiv (TableRefresh.swapEntry a) _ _
    rintro ⟨H,v⟩
    simp [TableRefresh.swapEntry]
  simpa only [← Finset.univ_product_univ, Finset.expect_product, Fintype.expect_const] using law

private def reflect (p : K) : K ≃ K where
  toFun x := p - x
  invFun x := p - x
  left_inv x := sub_sub_cancel p x
  right_inv x := sub_sub_cancel p x

/-- Full joint change of variables. The score may inspect the complete
table and may replay the prefix against it. The affine relabeling for the
second answer makes the opposite key uniform before either address is used. -/
theorem mean_reindex (p a : K) (f : (K → K) → K → ℝ) :
    (𝔼 H : K → K, f H (p - H a)) = 𝔼 H : K → K, 𝔼 t : K, 𝔼 u : K,
      f (Function.update (Function.update H t (u - a)) a (p - t)) t := by
  calc
    _ = 𝔼 H : K → K, 𝔼 v : K, f (Function.update H a v) (p - v) :=
      mean_lookup a (fun H v => f H (p - v))
    _ = 𝔼 H : K → K, 𝔼 t : K, f (Function.update H a (p - t)) t := by
      apply Finset.expect_congr rfl
      intro H _
      apply Fintype.expect_equiv (reflect p) _ _
      intro v
      simp [reflect, sub_sub_cancel]
    _ = 𝔼 t : K, 𝔼 H : K → K, f (Function.update H a (p - t)) t := Finset.expect_comm _ _ _
    _ = 𝔼 t : K, 𝔼 H : K → K, 𝔼 u : K,
        f (Function.update (Function.update H t (u - a)) a (p - t)) t := by
      apply Finset.expect_congr rfl
      intro t _
      refine (mean_lookup t (fun H _ => f (Function.update H a (p - t)) t)).trans ?_
      apply Finset.expect_congr rfl
      intro H _
      apply Fintype.expect_equiv (Equiv.addRight a) _ _
      intro v
      simp
    _ = _ := Finset.expect_comm _ _ _

theorem collision_density (p a : K) :
    (𝔼 H : K → K, if p - H a = a then (1 : ℝ) else 0) = (Fintype.card K : ℝ)⁻¹ := by
  rw [mean_lookup a (fun _ v => if p - v = a then (1 : ℝ) else 0)]
  have swap : (𝔼 v : K, if p - v = a then (1 : ℝ) else 0) =
      𝔼 t : K, if t = a then (1 : ℝ) else 0 :=
    Fintype.expect_equiv (reflect p) _ _ (fun _ => rfl)
  simp_rw [swap]
  rw [Fintype.expect_const]
  simp

end Reindex

section Games

variable (pre : Prefix K Q V Z M w) (choose : M → Option Bool) (tail : Continuation K Q V Z M O w)

/-- The real oracle and workspace both continue without a program write. -/
@[expose] noncomputable def realAt (p : K) (H : Tables K Q V) (a : K) : ℝ :=
  ∑ m, tail.accept H m (flight (choose m) a (p - H.1 a)) (pre.branch H m)

/-- A skipped or rejected first flight makes no write. The accepted branch
uses the updated table and precisely the pre-disclosure residual state. -/
@[expose] noncomputable def programmedAt (p : K) (H : Tables K Q V) (a t u : K) : ℝ :=
  ∑ m, let G := if (choose m).isSome then updated H p a t u else H
    tail.accept G m (flight (choose m) a t) (pre.branch H m)

variable [Fintype V]

@[expose] noncomputable def realAccept (p : K) : ℝ :=
  𝔼 H : Tables K Q V, 𝔼 a : K, realAt pre choose tail p H a

/-- Fix the proposed opposite key before the draws. It enters the
experiment only through the permitted write on an issued flight. -/
@[expose] noncomputable def programmedWith (p u : K) : ℝ :=
  𝔼 H : Tables K Q V, 𝔼 a : K, 𝔼 t : K, programmedAt pre choose tail p H a t u

@[expose] noncomputable def programmedAccept (p : K) : ℝ :=
  𝔼 u : K, programmedWith pre choose tail p u

end Games

section Parts

variable (pre : Prefix K Q V Z M w) (choose : M → Option Bool) (tail : Continuation K Q V Z M O w)

private noncomputable def waitingAt (H : Tables K Q V) : ℝ :=
  ∑ m, if (choose m).isNone then tail.accept H m .waiting (pre.branch H m) else 0

private noncomputable def rejectedAt (H : Tables K Q V) : ℝ :=
  ∑ m, match choose m with
  | none => 0
  | some b => tail.accept H m (.abort b) (pre.branch H m)

private noncomputable def sentAt (H G : Tables K Q V) (a t : K) : ℝ :=
  if t = a then 0 else ∑ m, match choose m with
  | none => 0
  | some b => tail.accept G m (.sent b (orient b a t)) (pre.branch H m)

omit [AddCommGroup K] [DecidableEq K] in
private theorem rejectedAt_bounds (H : Tables K Q V) :
    0 ≤ rejectedAt pre choose tail H ∧ rejectedAt pre choose tail H ≤ 1 := by
  unfold rejectedAt
  refine ⟨sum_nonneg fun m _ => ?_, ?_⟩
  · cases h : choose m
    · exact le_rfl
    · exact (tail.accept_bounds H m _ _).1
  · rw [← pre.branch_total H]
    refine sum_le_sum fun m _ => ?_
    cases h : choose m
    · exact sq_nonneg _
    · exact (tail.accept_bounds H m _ _).2

private theorem realAt_parts (p : K) (H : Tables K Q V) (a : K) :
    realAt pre choose tail p H a = waitingAt pre choose tail H +
      (if p - H.1 a = a then rejectedAt pre choose tail H else 0) + sentAt pre choose tail H H a (p - H.1 a) := by
  unfold realAt sentAt waitingAt rejectedAt
  by_cases collision : p - H.1 a = a
  · rw [ite_eq_left collision, ite_eq_left collision, add_zero, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    cases choose m <;> simp [flight, collision]
  · rw [ite_eq_right collision, add_zero, ite_eq_right collision, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    cases choose m <;> simp [flight, collision]

private theorem programmedAt_parts (p : K) (H : Tables K Q V) (a t u : K) :
    programmedAt pre choose tail p H a t u = waitingAt pre choose tail H +
      (if t = a then rejectedAt pre choose tail H else 0) + sentAt pre choose tail H (updated H p a t u) a t := by
  unfold programmedAt sentAt waitingAt rejectedAt
  by_cases collision : t = a
  · rw [ite_eq_left collision, ite_eq_left collision, add_zero, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    cases choose m <;> simp [flight, updated, collision]
  · rw [ite_eq_right collision, add_zero, ite_eq_right collision, ← sum_add_distrib]
    refine sum_congr rfl fun m _ => ?_
    cases choose m <;> simp [flight, collision]

private theorem encoded_updates (H : Tables K Q V) (p a t u : K) (x : K ⊕ Q)
    (awayA : x ≠ .inl a) (awayT : x ≠ .inl t) :
    (updated H p a t u).encode pre.mr pre.proof x = H.encode pre.mr pre.proof x := by
  cases x with
  | inl k =>
    exact congrArg pre.mr (updated_other H p a t u k (fun h => awayA (congrArg Sum.inl h))
      (fun h => awayT (congrArg Sum.inl h)))
  | inr q => simp [Tables.encode]

private theorem pair_energy (H : Tables K Q V) (p u : K) (φ : Workspace K Q Z w) :
    (∑ pair : K × K, ‖Hybrid.queryGate ((updated H p pair.1 pair.2 u).encode pre.mr pre.proof) φ -
      Hybrid.queryGate (H.encode pre.mr pre.proof) φ‖ ^ 2) ≤
        (2 * Real.sqrt (2 * (Fintype.card K : ℝ))) ^ 2 * ‖φ‖ ^ 2 := by
  let weight (k : K) := QueryAmplitude.mass (Hybrid.amplitudes φ) (.inl k)
  let d : ℝ := Fintype.card K
  have restricted : (∑ k : K, weight k) ≤ ‖φ‖ ^ 2 := by
    rw [← Hybrid.total_mass, Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg fun q _ => QueryAmplitude.mass_nonneg (Hybrid.amplitudes φ) (Sum.inr q))
  have fstSum : (∑ pair : K × K, weight pair.1) = d * ∑ k : K, weight k := by
    rw [Fintype.sum_prod_type, mul_sum]
    simp [d, nsmul_eq_mul]
  have sndSum : (∑ pair : K × K, weight pair.2) = d * ∑ k : K, weight k := by
    simp [Fintype.sum_prod_type, d, nsmul_eq_mul]
  calc
    _ ≤ ∑ pair : K × K, 4 * (weight pair.1 + weight pair.2) := by
      refine sum_le_sum fun pair _ => ?_
      have h := HiddenPair.pair_gate_gap (H.encode pre.mr pre.proof)
        ((updated H p pair.1 pair.2 u).encode pre.mr pre.proof) (.inl pair.1) (.inl pair.2)
        (encoded_updates pre H p pair.1 pair.2 u) φ
      rw [dist_eq_norm] at h
      have square := pow_le_pow_left₀ (norm_nonneg _) h 2
      simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
        Real.sq_sqrt (add_nonneg (QueryAmplitude.mass_nonneg _ _) (QueryAmplitude.mass_nonneg _ _))] using square
    _ = 4 * (d * ∑ k : K, weight k) + 4 * (d * ∑ k : K, weight k) := by
      rw [← mul_sum, sum_add_distrib, fstSum, sndSum, mul_add]
    _ ≤ 4 * (d * ‖φ‖ ^ 2) + 4 * (d * ‖φ‖ ^ 2) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left restricted (by positivity)) (by norm_num))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left restricted (by positivity)) (by norm_num))
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; simp only [d]; ring

/-- Keep the same measured continuation after the write, and change only
the prefix table. Nonissuing histories are retained at zero accepted weight
for this comparison, preserving the normalization of the joint vectors. -/
private theorem sent_gap_at (H : Tables K Q V) (p u : K) :
    |(𝔼 a : K, 𝔼 t : K, sentAt pre choose tail (updated H p a t u) (updated H p a t u) a t) -
      (𝔼 a : K, 𝔼 t : K, sentAt pre choose tail H (updated H p a t u) a t)| ≤
      2 * (MeasuredQueries.queries pre.schedule : ℝ) * Real.sqrt (2 / Fintype.card K) := by
  let J := (K × K) × M
  let G (x : K × K) := updated H p x.1 x.2 u
  let wa (_ : J) : ℝ≥0 := (Fintype.card K : ℝ≥0)⁻¹ ^ 2
  let v (src : K × K → Tables K Q V) (j : J) := pre.branch (src j.1) j.2
  let post (j : J) := tail.post (G j.1) j.2 (flight (choose j.2) j.1.1 j.1.2)
  let event (j : J) := if j.1.2 = j.1.1 ∨ (choose j.2).isNone then ∅ else
    tail.event (G j.1) j.2 (flight (choose j.2) j.1.1 j.1.2)
  have weights (f : J → ℝ) : (∑ j, (wa j : ℝ) * f j) = 𝔼 a : K, 𝔼 t : K, ∑ m, f ((a,t),m) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [wa, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast,
      Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum, mul_assoc, pow_two]
  have unit (src : K × K → Tables K Q V) : (∑ j, (wa j : ℝ) * ‖v src j‖ ^ 2) = 1 := by
    rw [weights]
    simp only [v, Prefix.branch_total, Fintype.expect_const]
  have score_eq (src : K × K → Tables K Q V) :
      (∑ j, (wa j : ℝ) * measureProb (post j (v src j)) (event j)) =
        𝔼 a : K, 𝔼 t : K, sentAt pre choose tail (src (a,t)) (G (a,t)) a t := by
    rw [weights]
    refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun t _ => ?_
    by_cases eq : t = a
    · simp [sentAt, event, eq, measureProb]
    · rw [sentAt, ite_eq_right eq]
      refine sum_congr rfl fun m _ => ?_
      cases choice : choose m <;> simp [event, post, v, flight, choice, eq, Continuation.accept, measureProb]
  have diff := RefreshDistance.abs_weighted_post_sub_le wa (v G) (v (fun _ => H)) post event
    (unit G) (unit (fun _ => H))
  rw [score_eq G, score_eq (fun _ => H)] at diff
  refine diff.trans ?_
  let d : ℝ := Fintype.card K
  have pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let count : ℝ := MeasuredQueries.queries pre.schedule
  have all : (∑ j : J, ‖v G j - v (fun _ => H) j‖ ^ 2) ≤ (2 * √(2 * d) * count) ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact MeasuredQueries.sensitivity_of_query_energy pre.schedule (H.encode pre.mr pre.proof)
      (fun pair => (G pair).encode pre.mr pre.proof) (2 * √(2 * d)) (by positivity)
      (pair_energy pre H p u) pre.state pre.normalized
  have energy : (∑ j : J, (wa j : ℝ) * ‖v G j - v (fun _ => H) j‖ ^ 2) ≤
      (2 * count * √(2 / d)) ^ 2 := by
    simp only [wa, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_natCast, ← mul_sum]
    calc
      _ ≤ d⁻¹ ^ 2 * (2 * √(2 * d) * count) ^ 2 := mul_le_mul_of_nonneg_left all (sq_nonneg _)
      _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
        field_simp
  exact (Real.sqrt_le_iff.mpr ⟨by positivity, energy⟩)

private theorem sent_reindex (F : Q → V) (p : K) :
    (𝔼 h : K → K, 𝔼 a : K, sentAt pre choose tail (h,F) (h,F) a (p - h a)) =
      𝔼 u : K, 𝔼 h : K → K, 𝔼 a : K, 𝔼 t : K,
        let G := updated (h,F) p a t u
        sentAt pre choose tail G G a t := by
  let value (h : K → K) (a t u : K) : ℝ :=
    let G := updated (h,F) p a t u
    sentAt pre choose tail G G a t
  calc
    _ = 𝔼 a : K, 𝔼 h : K → K, sentAt pre choose tail (h,F) (h,F) a (p - h a) :=
      Finset.expect_comm _ _ _
    _ = 𝔼 a : K, 𝔼 h : K → K, 𝔼 t : K, 𝔼 u : K, value h a t u := by
      apply Finset.expect_congr rfl
      intro a _
      rw [mean_reindex p a (fun h t => sentAt pre choose tail (h,F) (h,F) a t)]
      refine Finset.expect_congr rfl fun h _ => Finset.expect_congr rfl fun t _ =>
        Finset.expect_congr rfl fun u _ => ?_
      by_cases eq : t = a
      · simp [sentAt, value, eq]
      · simp [value, updated, eq]
    _ = 𝔼 h : K → K, 𝔼 a : K, 𝔼 t : K, 𝔼 u : K, value h a t u :=
      Finset.expect_comm _ _ _
    _ = 𝔼 h : K → K, 𝔼 u : K, 𝔼 a : K, 𝔼 t : K, value h a t u := by
      refine Finset.expect_congr rfl fun h _ => ?_
      calc
        _ = 𝔼 a : K, 𝔼 u : K, 𝔼 t : K, value h a t u :=
          Finset.expect_congr rfl fun a _ => Finset.expect_comm _ _ _
        _ = _ := Finset.expect_comm _ _ _
    _ = _ := Finset.expect_comm _ _ _

private theorem real_collision (F : Q → V) (p : K) :
    let reject := 𝔼 h : K → K, 𝔼 a : K, if p - h a = a then rejectedAt pre choose tail (h,F) else 0
    0 ≤ reject ∧ reject ≤ (Fintype.card K : ℝ)⁻¹ := by
  dsimp only
  constructor
  · exact Finset.expect_nonneg fun h _ => Finset.expect_nonneg fun a _ => by
      split <;> first | exact (rejectedAt_bounds pre choose tail (h,F)).1 | rfl
  · rw [Finset.expect_comm]
    refine Finset.expect_le univ_nonempty fun a _ => ?_
    calc
      _ ≤ 𝔼 h : K → K, if p - h a = a then (1 : ℝ) else 0 := by
        refine Finset.expect_le_expect fun h _ => ?_
        split <;> first | exact (rejectedAt_bounds pre choose tail (h,F)).2 | rfl
      _ = _ := collision_density p a

private theorem programmed_collision (F : Q → V) :
    let reject := 𝔼 h : K → K, 𝔼 a : K, 𝔼 t : K, if t = a then rejectedAt pre choose tail (h,F) else 0
    0 ≤ reject ∧ reject ≤ (Fintype.card K : ℝ)⁻¹ := by
  dsimp only
  constructor
  · exact Finset.expect_nonneg fun h _ => Finset.expect_nonneg fun a _ => Finset.expect_nonneg fun t _ => by
      split <;> first | exact (rejectedAt_bounds pre choose tail (h,F)).1 | rfl
  · refine Finset.expect_le univ_nonempty fun h _ => Finset.expect_le univ_nonempty fun a _ => ?_
    calc
      _ ≤ 𝔼 t : K, if t = a then (1 : ℝ) else 0 := by
        refine Finset.expect_le_expect fun t _ => ?_
        split <;> first | exact (rejectedAt_bounds pre choose tail (h,F)).2 | rfl
      _ = _ := by simp

/-- Fixed proof table and fixed honest normal key. The choice and the live
quantum history can depend on all earlier oracle queries. -/
theorem gap_fixedProof (F : Q → V) (p : K) :
    |(𝔼 h : K → K, 𝔼 a : K, realAt pre choose tail p (h,F) a) -
      (𝔼 u : K, 𝔼 h : K → K, 𝔼 a : K, 𝔼 t : K, programmedAt pre choose tail p (h,F) a t u)| ≤
        2 * (MeasuredQueries.queries pre.schedule : ℝ) * √(2 / Fintype.card K) + (Fintype.card K : ℝ)⁻¹ := by
  let c₁ := 𝔼 h : K → K, 𝔼 a : K, if p - h a = a then rejectedAt pre choose tail (h,F) else 0
  let c₂ := 𝔼 h : K → K, 𝔼 a : K, 𝔼 t : K, if t = a then rejectedAt pre choose tail (h,F) else 0
  let s₁ := 𝔼 h : K → K, 𝔼 a : K, sentAt pre choose tail (h,F) (h,F) a (p - h a)
  let s₂ := 𝔼 u : K, 𝔼 h : K → K, 𝔼 a : K, 𝔼 t : K,
    sentAt pre choose tail (h,F) (updated (h,F) p a t u) a t
  let W := 𝔼 h : K → K, waitingAt pre choose tail (h,F)
  have lhs : (𝔼 h : K → K, 𝔼 a : K, realAt pre choose tail p (h,F) a) = W + c₁ + s₁ := by
    simp only [realAt_parts, expect_add_distrib, Fintype.expect_const, W, c₁, s₁]
  have rhs : (𝔼 u : K, 𝔼 h : K → K, 𝔼 a : K, 𝔼 t : K, programmedAt pre choose tail p (h,F) a t u) =
      W + c₂ + s₂ := by
    simp only [programmedAt_parts, expect_add_distrib, Fintype.expect_const, W, c₂, s₂]
  have okSent : |s₁ - s₂| ≤ 2 * (MeasuredQueries.queries pre.schedule : ℝ) * √(2 / Fintype.card K) := by
    unfold s₁ s₂
    rw [sent_reindex pre choose tail F p, ← expect_sub_distrib]
    apply (Finset.abs_expect_le _ _).trans
    refine Finset.expect_le univ_nonempty fun u _ => ?_
    rw [← expect_sub_distrib]
    apply (Finset.abs_expect_le _ _).trans
    exact Finset.expect_le univ_nonempty fun h _ => sent_gap_at pre choose tail (h,F) p u
  have b₁ := real_collision pre choose tail F p
  have b₂ := programmed_collision pre choose tail F
  change 0 ≤ c₁ ∧ c₁ ≤ (Fintype.card K : ℝ)⁻¹ at b₁
  change 0 ≤ c₂ ∧ c₂ ≤ (Fintype.card K : ℝ)⁻¹ at b₂
  have okCollision : |c₁ - c₂| ≤ (Fintype.card K : ℝ)⁻¹ := by
    exact abs_sub_le_iff.mpr ⟨by linarith [b₁.2,b₂.1], by linarith [b₂.2,b₁.1]⟩
  rw [lhs, rhs, show W + c₁ + s₁ - (W + c₂ + s₂) = (s₁ - s₂) + (c₁ - c₂) by ring]
  exact (abs_add_le _ _).trans (add_le_add okSent okCollision)

variable [Fintype V] [Nonempty V]

/-- The two-write first-flight hybrid with the proof table independently
sampled once and retained. The collision difference is charged once since
both rejected-flight contributions lie in `[0, 1/|K|]`. -/
theorem gap (p : K) : |realAccept pre choose tail p - programmedAccept pre choose tail p| ≤
    2 * (MeasuredQueries.queries pre.schedule : ℝ) * √(2 / Fintype.card K) + (Fintype.card K : ℝ)⁻¹ := by
  have splitTables (f : Tables K Q V → ℝ) :
      (𝔼 H : Tables K Q V, f H) = 𝔼 F : Q → V, 𝔼 h : K → K, f (h,F) := by
    calc
      _ = 𝔼 h : K → K, 𝔼 F : Q → V, f (h,F) := by
        rw [← Finset.univ_product_univ, Finset.expect_product]
      _ = _ := Finset.expect_comm _ _ _
  unfold realAccept programmedAccept programmedWith
  simp_rw [splitTables]
  rw [Finset.expect_comm (s := (univ : Finset K)) (t := (univ : Finset (Q → V))), ← expect_sub_distrib]
  apply (Finset.abs_expect_le _ _).trans
  exact Finset.expect_le univ_nonempty fun F _ => gap_fixedProof pre choose tail F p

end Parts

section Tapes

variable [Fintype V] [Nonempty V]

/-- Average over independent public setup and trusted private tapes. A
setup-dependent prefix can prepare arbitrary joint advice before using the
fresh tables. The same per-setup query cap charges preprocessing. -/
theorem averaged_gap {Tape : Type} [Fintype Tape] (draw : PMF Tape)
    (preFor : Tape → Prefix K Q V Z M w) (chooseFor : Tape → M → Option Bool)
    (tailFor : Tape → Continuation K Q V Z M O w) (keyFor : Tape → K) (queries : Nat)
    (cap : ∀ tape, MeasuredQueries.queries (preFor tape).schedule ≤ queries) :
    |ProofInterface.average draw (fun tape => realAccept (preFor tape) (chooseFor tape) (tailFor tape) (keyFor tape)) -
      ProofInterface.average draw (fun tape => programmedAccept (preFor tape) (chooseFor tape) (tailFor tape) (keyFor tape))| ≤
        2 * (queries : ℝ) * √(2 / Fintype.card K) + (Fintype.card K : ℝ)⁻¹ := by
  apply ProofInterface.average_gap_le
  intro tape
  refine (gap (preFor tape) (chooseFor tape) (tailFor tape) (keyFor tape)).trans ?_
  have h : (MeasuredQueries.queries (preFor tape).schedule : ℝ) ≤ queries := by exact_mod_cast cap tape
  gcongr

end Tapes

section Native

open Cslib Cslib.Crypto.Protocols.UC

omit [Fintype K] [DecidableEq K] in
theorem real_addresses (P : Real.Primitives K) (ρ : Real.ReceiverTape P) (b : Bool) :
    Real.addresses P ρ b = orient b ρ.opposite (P.normalKey ρ.secret ρ.error - P.H ρ.opposite) := by
  funext j
  cases b <;> cases j <;> simp [Real.addresses, orient]

omit [Fintype K] in
theorem receiver_choose (P : Real.Primitives K) [DecidableEq P.Challenge]
    (ρ : Real.ReceiverTape P) (b : Bool) :
    let a := ρ.opposite
    let t := P.normalKey ρ.secret ρ.error - P.H a
    Real.receiverStep P ρ .waitChoice (.choose b) =
      if t = a then (.abort, .closed)
      else (.send (.addresses (orient b a t)), .waitChallenge b (orient b a t)) := by
  cases b <;> simp [Real.receiverStep, real_addresses, orient, eq_comm]

/-- The party activation that publishes the packet also updates the actual
network log and the honest receiver state. The scheduler still owns delivery. -/
@[expose] def resumeFlight {P : Real.Primitives K} (s : Network.State P) : Flight K → Network.State P
  | .waiting => s
  | .abort _ => {s with receiver := .closed, output := some .aborted}
  | .sent b addresses =>
    { s with
      receiver := .waitChallenge b addresses
      fromReceiver := s.fromReceiver.push (.addresses addresses) }

omit [Fintype K] in
theorem native_choose (P : Real.Primitives K) [DecidableEq P.Challenge]
    (draw : Nat → ProbComp (Real.ReceiverTape P × Real.SenderTape P)) (κ : Nat)
    (s : Network.State P) (pending : s.receiver = .waitChoice) (b : Bool) :
    let a := s.receiverTape.opposite
    let t := P.normalKey s.receiverTape.secret s.receiverTape.error - P.H a
    Execution.native (Network.protocol P draw) κ ({0} : Finset (Fin 2)) s (.honestParty 1 (.choose b)) =
      pure (.party none, resumeFlight s (flight (some b) a t)) := by
  rw [Execution.native_real_step]
  simp only [Execution.real, Execution.route, Network.partyStep, Network.receiverActivate,
    Finset.mem_singleton, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Prod.map]
  rw [pending, receiver_choose]
  by_cases equal : P.normalKey s.receiverTape.secret s.receiverTape.error - P.H s.receiverTape.opposite =
      s.receiverTape.opposite
  · simp [flight, equal, resumeFlight]
    rfl
  · simp [flight, equal, resumeFlight]
    rfl

end Native

end EchoOT.SenderProgramming
