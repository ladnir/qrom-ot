module

public import QromOT.Concrete.Field64
public import QromOT.Algebra.Label
public import QromOT.Concrete.Compact.Decoder
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Vandermonde

/-! # The shortened binary BCH(317,272) code

The generator has exponents given below, low coefficient first. Its roots of orders
`α, ..., α¹⁰` are certified by polynomial divisibility over `ZMod 2`; a Vandermonde
argument proves minimum Hamming distance at least eleven.
-/

@[expose] public section

namespace QromOT.BatchOT.Soft169.BCH

open Polynomial Finset Field64

private def exponents : List ℕ :=
  [0,1,4,5,6,7,8,9,13,14,15,19,22,23,25,26,29,31,33,34,35,37,39,42,45]

/-- Pack the sparse coefficients of `G(X^j)`. -/
private def mask (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | e :: es => 2^(j*e) ^^^ mask j es

/-- Binary BCH generator, represented on the wire by the bit mask `0x24aea6c8e3f3`. -/
noncomputable def generator : (ZMod 2)[X] := toPoly 0x24aea6c8e3f3

private theorem mask_value : mask 1 exponents = 0x24aea6c8e3f3 := by decide +kernel

private theorem high_coeff : generator.coeff 45 = 1 := by
  rw [generator, coeff_toPoly]
  decide +kernel

private theorem generator_degree_le : generator.natDegree ≤ 45 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [generator, coeff_toPoly]
  have hh : 0x24aea6c8e3f3 < 2^i := lt_of_lt_of_le (b := 2^46) (by decide +kernel)
    (Nat.pow_le_pow_right (by decide) hi)
  simp [Nat.testBit_eq_false_of_lt hh]

theorem generator_natDegree : generator.natDegree = 45 :=
  natDegree_eq_of_le_of_coeff_ne_zero generator_degree_le (high_coeff ▸ one_ne_zero)

theorem generator_monic : generator.Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ generator_degree_le high_coeff

/-- The systematic code polynomial. Bits from degree 45 on are the label. -/
noncomputable def codePoly (m : Label) : (ZMod 2)[X] :=
  let u := X^45 * ofFn 272 m
  u - u %ₘ generator

/-- Binary codeword with low coefficient at index zero. -/
noncomputable def encode (m : Label) : Fin 317 → ZMod 2 :=
  fun i => (codePoly m).coeff i

private theorem remainder_small (u : (ZMod 2)[X]) :
    (u %ₘ generator).natDegree < 45 := by
  rw [← generator_natDegree]
  apply natDegree_modByMonic_lt _ generator_monic
  exact fun h => by simpa [h] using generator_natDegree

private theorem codePoly_degree (m : Label) : (codePoly m).natDegree < 317 := by
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  apply max_lt _ (lt_trans (remainder_small _) (by decide))
  have h := natDegree_mul_le (p := X^45) (q := ofFn 272 m)
  have hm := ofFn_natDegree_lt (by decide : 1 ≤ 272) m
  simp only [natDegree_X_pow] at h
  omega

theorem systematic (m : Label) (i : Fin 272) : encode m ⟨45+i, by omega⟩ = m i := by
  unfold encode codePoly
  change (X^45 * ofFn 272 m - (X^45 * ofFn 272 m) %ₘ generator).coeff (45+i.val) = _
  rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (remainder_small _) (by omega)),
      sub_zero, coeff_X_pow_mul']
  simp

theorem encode_injective : Function.Injective encode := by
  intro a b h
  funext i
  rw [← systematic a i, h, systematic]

private theorem generator_dvd (m : Label) : generator ∣ codePoly m := by
  unfold codePoly
  generalize X^45 * ofFn 272 m = u
  exact ⟨u /ₘ generator, by linear_combination -(modByMonic_add_div u generator)⟩

private abbrev F := AlgebraicClosure (ZMod 2)

private theorem modulus_nonconstant : (toPoly 529).degree ≠ 0 := by
  intro h
  have hh : (toPoly 529).natDegree = 0 := natDegree_eq_of_degree_eq_some h
  have hh' := coeff_eq_zero_of_natDegree_lt (p := toPoly 529) (n := 9) (by omega)
  rw [coeff_toPoly] at hh'
  exact (by decide +kernel : ¬(if (529:ℕ).testBit 9 = true then (1:ZMod 2) else 0) = 0) hh'

private noncomputable def alpha : F :=
  (IsAlgClosed.exists_aeval_eq_zero F (toPoly 529) modulus_nonconstant).choose

private theorem alpha_root : aeval alpha (toPoly 529) = 0 :=
  (IsAlgClosed.exists_aeval_eq_zero F (toPoly 529) modulus_nonconstant).choose_spec

private theorem eval_multiple {v k : ℕ} (h : v = clmul k 529) :
    aeval alpha (toPoly v) = 0 := by
  rw [h, toPoly_clmul _ _ (by decide +kernel), map_mul, alpha_root, mul_zero]

/-- Divisibility witness computed by carry-less long division. Correctness of the
division algorithm is unnecessary: each use checks the multiplication identity. -/
private def quotMask (v : ℕ) : ℕ :=
  let rec go : ℕ → ℕ → ℕ → ℕ
    | 0, _, q => q
    | n+1, a, q =>
      if a.testBit (n+9) then go n (a ^^^ (529 <<< n)) (q ^^^ (1 <<< n))
      else go n a q
  go 504 v 0

private theorem alpha_pow : alpha^511 = 1 := by
  have hx := eval_multiple (k := quotMask (2^511 ^^^ 1)) (v := 2^511 ^^^ 1) (by decide +kernel)
  rw [toPoly_xor, toPoly_two_pow, toPoly_one, map_add, map_pow, aeval_X, map_one] at hx
  simpa [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left hx

private theorem alpha_pow_ne {j u k : ℕ} (hu : u < 2^128)
    (h : clmul (2^j ^^^ 1) u = clmul k 529 ^^^ 1) : alpha^j ≠ 1 := by
  intro he
  have hh := congrArg (fun n => aeval alpha (toPoly n)) h
  rw [toPoly_clmul _ _ hu, toPoly_xor, toPoly_two_pow, toPoly_one, map_mul, map_add,
    map_pow, aeval_X, map_one, he, toPoly_xor, toPoly_clmul _ _ (by decide +kernel),
    toPoly_one, map_add, map_mul, alpha_root, map_one] at hh
  simp [CharTwo.add_self_eq_zero] at hh

private theorem alpha_order : orderOf alpha = 511 := by
  refine orderOf_eq_of_pow_and_pow_div_prime alpha_pow ?_
  intro p hp hpdiv
  rw [show 511 = 7*73 by decide] at hpdiv
  have hp' := hp.dvd_mul.mp hpdiv
  rcases hp' with h | h
  · obtain rfl := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp h |>.resolve_left hp.ne_one
    exact alpha_pow_ne (j := 73) (u := 28) (k := 0x1ce93d751219c2f6cd) (by decide) (by decide +kernel)
  · obtain rfl := (Nat.dvd_prime (by decide : Nat.Prime 73)).mp h |>.resolve_left hp.ne_one
    exact alpha_pow_ne (j := 7) (u := 488) (k := 0x79) (by decide) (by decide +kernel)

private theorem eval_mask (x : F) (j : ℕ) (es : List ℕ) :
    aeval (x^j) (toPoly (mask 1 es)) = aeval x (toPoly (mask j es)) := by
  induction es with
  | nil => simp [mask, toPoly_zero]
  | cons n es ih =>
    simp only [mask, one_mul, toPoly_xor, toPoly_two_pow, map_add, map_pow, aeval_X, ih]
    rw [pow_mul]

private theorem generator_roots (k : Fin 10) : aeval (alpha^(k.val+1)) generator = 0 := by
  rw [generator, ← mask_value, eval_mask]
  apply eval_multiple (k := quotMask _)
  have h : ∀ i : Fin 10, mask (i.val+1) exponents =
      clmul (quotMask (mask (i.val+1) exponents)) 529 := by decide +kernel
  exact h k

private theorem code_syndrome (m : Label) (k : Fin 10) :
    ∑ i : Fin 317, algebraMap (ZMod 2) F (encode m i) *
      (alpha^i.val)^(k.val+1) = 0 := by
  have h := aeval_eq_zero_of_dvd_aeval_eq_zero (generator_dvd m) (generator_roots k)
  have hw : toFn 317 (codePoly m) = encode m := by
    funext i; simp [toFn, encode, LinearMap.pi]
  have he0 : ofFn 317 (toFn 317 (codePoly m)) = codePoly m :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (codePoly_degree m)
  rw [hw] at he0
  rw [← he0, ofFn_eq_sum_monomial, map_sum] at h
  simp only [aeval_monomial, ← pow_mul] at h ⊢
  simpa only [Nat.mul_comm (k.val + 1)] using h

/-- Eleven is a proved lower bound on Hamming distance for the exact binary generator. -/
theorem distance (a b : Label) (hne : a ≠ b) :
    11 ≤ (univ.filter fun i => encode a i ≠ encode b i).card := by
  classical
  let D := univ.filter fun i => encode a i ≠ encode b i
  let E : Fin D.card ≃ D := D.equivFin.symm
  let node := fun (j : Fin D.card) => alpha^((E j).val.val)
  let delta := fun (i : Fin 317) => algebraMap (ZMod 2) F (encode a i - encode b i)
  have hnode (j : Fin D.card) : node j ≠ 0 := by
    apply pow_ne_zero
    intro h
    have := alpha_pow
    rw [h, zero_pow (by decide : 511 ≠ 0)] at this
    exact zero_ne_one this
  have hinj : Function.Injective node := by
    intro u v huv
    apply E.injective
    apply Subtype.ext
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := alpha) _ _ huv
    all_goals change _ < orderOf alpha; rw [alpha_order]; exact lt_trans (Fin.isLt _) (by decide)
  by_contra! h
  change D.card < 11 at h
  have check (k : Fin D.card) :
      ∑ j : Fin D.card, (delta (E j).val * node j) * node j ^ k.val = 0 := by
    let l : Fin 10 := ⟨k.val, by omega⟩
    have ha := code_syndrome a l
    have hb := code_syndrome b l
    have hfull : ∑ i : Fin 317, delta i * (alpha^i.val)^(k.val+1) = 0 := by
      dsimp only [delta]
      simp_rw [map_sub, sub_mul]
      rw [sum_sub_distrib]
      exact sub_eq_zero.mpr (ha.trans hb.symm)
    let f := fun (i : Fin 317) => delta i * (alpha^i.val)^(k.val+1)
    have hs : ∑ i ∈ D, f i = 0 := by
      rw [sum_subset (subset_univ D), hfull]
      intro i _ hi
      have he : encode a i = encode b i := by
        by_contra hn
        exact hi (mem_filter.mpr ⟨mem_univ _, hn⟩)
      simp [f, delta, he]
    have hex := E.sum_comp fun (j : D) => f j.val
    rw [sum_coe_sort] at hex
    rw [← hex] at hs
    simpa only [f, node, pow_succ', mul_assoc] using hs
  have hzero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj check
  apply hne
  apply encode_injective
  funext i
  by_contra hi
  let u : D := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have h0 := congrFun hzero (E.symm u)
  change delta (E (E.symm u)).val * node (E.symm u) = 0 at h0
  have hd := (mul_eq_zero.mp h0).resolve_right (hnode _)
  rw [E.apply_symm_apply] at hd
  have hx : (algebraMap (ZMod 2) F) (encode a i - encode b i) = 0 := hd
  exact hi (sub_eq_zero.mp ((algebraMap (ZMod 2) F).injective (hx.trans (map_zero _).symm)))

/-- Boolean bit representation of the systematic encoding. -/
noncomputable def bitword (m : Label) : Fin 317 → Bool :=
  fun i => decide (encode m i ≠ 0)

private theorem boolBit_inj : Function.Injective (fun b : ZMod 2 => decide (b ≠ 0)) := by
  decide +kernel

theorem bitword_inj : Function.Injective bitword := by
  intro a b h
  apply encode_injective
  funext i
  exact boolBit_inj (congrFun h i)

/-- Lexicographic codeword order, beginning with the least significant polynomial coefficient. -/
@[instance_reducible] noncomputable def codewordOrder : LinearOrder Label :=
  LinearOrder.lift' (fun b => List.ofFn (bitword b)) (fun _ _ h => bitword_inj (List.ofFn_injective h))

/-- Canonical integer coordinate on the decryption circle in units of 1/390. -/
def residue (x : ℤ) : ℕ := (x % (390*9901)).toNat

private theorem residue_lt (x : ℤ) : residue x < 2*(195*9901) := by
  apply (Int.toNat_lt (Int.emod_nonneg _ (by decide : (390*9901:ℤ) ≠ 0))).mpr
  exact Int.emod_lt_of_pos _ (by decide)

private theorem bitword_distance (a b : Label) (hn : a ≠ b) :
    11 ≤ (univ.filter fun i => bitword a i ≠ bitword b i).card := by
  have h : (univ.filter fun i => bitword a i ≠ bitword b i) =
      (univ.filter fun i => encode a i ≠ encode b i) := by
    ext i
    exact mem_filter.trans <| by simp only [mem_univ, true_and, mem_filter]; exact not_congr boolBit_inj.eq_iff
  rw [h]
  exact distance a b hn

/-- Exact finite candidate-list specification of the soft BCH receiver, including lexicographic
ties and the zero-label fallback. The input holds the signed scaled coordinates before bit rounding. -/
noncomputable def decode (w : Fin 317 → ℤ) : Label :=
  letI := codewordOrder
  let z := fun i => residue (w i)
  (Decoder.decode univ bitword (390*9901) 11
    (fun i => Decoder.reliability (195*9901) (z i))
    (fun i => Decoder.hardBit (195*9901) (z i))).getD 0

/-- Every set of eleven coordinates has total circular distance strictly below 11/4
of the circumference. Under this condition the exact encoder and decoder recover the message. -/
theorem decode_correct (c : Label) (w : Fin 317 → ℤ)
    (h : ∀ I : Finset (Fin 317), I.card = 11 →
      4 * (∑ i ∈ I, Decoder.circleDist (195*9901) (residue (w i)) (bitword c i)) <
        11 * (390*9901)) : decode w = c := by
  let _ := codewordOrder
  have hdec := Decoder.decode_circle (Label := Label) univ bitword (195*9901) 11
    (fun i => residue (w i)) c (fun i _ => residue_lt (w i)) (by simp)
    (fun b hn => bitword_distance c b (Ne.symm hn)) (fun I _ hc => h I hc)
  exact congrArg (·.getD 0) hdec

end QromOT.BatchOT.Soft169.BCH
