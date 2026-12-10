module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.CharP.Two

/-!
# The shortened Hamming code `𝔽₂²⁷² → 𝔽₂²⁸¹` of the batch OT row ciphertext

Positions are `1, …, 281`; a word `x : Fin 281 → ZMod 2` stores position `i + 1` at index `i`.
The parity-check matrix has as column `p` the 9-bit binary representation of `p`, so the
syndrome of a word is the XOR of the positions holding a one (`syndrome`), equivalently the
𝔽₂-linear map `syndromeBits` read in binary (`testBit_syndrome`).

The nine powers of two `1, 2, …, 256` are parity positions (`parPos`); the other 272 are data
positions, enumerated increasingly by `dataPos`. `encode` places data bit `k` at `dataPos k` and
sets the parity bit at `2ᵇ` to the XOR of the data bits whose position has bit `b` set, which
makes the syndrome zero (`syndrome_encode`). `decode` flips the bit indexed by the syndrome when
it lies in `[1, 281]` and reads the data bits; it corrects every error of Hamming weight at most
one (`decode_encode_add`).
-/

@[expose] public section

namespace EchoOT.BatchOT.Hamming281

/-! ### Binary digits -/

/-- The low nine binary digits of `n`, as a vector over `𝔽₂`. -/
def bits (n : ℕ) : Fin 9 → ZMod 2 := fun b => if n.testBit b then 1 else 0

theorem bits_xor (m n : ℕ) : bits (m ^^^ n) = bits m + bits n := by
  funext b
  simp only [bits, Nat.testBit_xor, Pi.add_apply]
  cases m.testBit b <;> cases n.testBit b <;> decide

@[simp] theorem bits_zero : bits 0 = 0 := by
  funext b; simp [bits]

theorem bits_two_pow (b : Fin 9) : bits (2 ^ b.val) = Pi.single b 1 := by
  funext c
  simp [bits, Nat.testBit_two_pow, Pi.single_apply, Fin.val_inj, eq_comm]

theorem eq_of_bits_eq {m n : ℕ} (hm : m < 512) (hn : n < 512) (h : bits m = bits n) :
    m = n := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < 9
  · have := congrFun h ⟨j, hj⟩
    simp only [bits] at this
    cases hmj : m.testBit j <;> cases hnj : n.testBit j <;> simp_all
  · have h512 : 512 ≤ 2 ^ j :=
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj) : 2 ^ 9 ≤ 2 ^ j)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

/-! ### The syndrome -/

instance instCommutativeNatXor : Std.Commutative Nat.xor := ⟨Nat.xor_comm⟩
instance instAssociativeNatXor : Std.Associative Nat.xor := ⟨Nat.xor_assoc⟩

/-- `𝔽₂`-vectors have characteristic two. -/
theorem vec_add_self {ι : Type*} (v : ι → ZMod 2) : v + v = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (v i)

/-- The syndrome map as an `𝔽₂`-linear map: bit `b` of the syndrome of `x` is the sum of the
coordinates `x i` whose position `i + 1` has bit `b` set. -/
def syndromeBits : (Fin 281 → ZMod 2) →ₗ[ZMod 2] (Fin 9 → ZMod 2) :=
  ∑ i : Fin 281, (LinearMap.proj i).smulRight (bits (i.val + 1))

theorem syndromeBits_apply (x : Fin 281 → ZMod 2) :
    syndromeBits x = ∑ i, x i • bits (i.val + 1) := by
  simp [syndromeBits]

theorem syndromeBits_apply_apply (x : Fin 281 → ZMod 2) (b : Fin 9) :
    syndromeBits x b = ∑ i : Fin 281, if (i.val + 1).testBit b then x i else 0 := by
  simp [syndromeBits_apply, Finset.sum_apply, bits]

/-- The syndrome of a word: the bitwise XOR of the positions `i + 1` with `x i = 1`. -/
def syndrome (x : Fin 281 → ZMod 2) : ℕ :=
  Finset.univ.fold Nat.xor 0 (fun i : Fin 281 => if x i = 1 then i.val + 1 else 0)

private theorem fold_lt {s : Finset (Fin 281)} {f : Fin 281 → ℕ} (hf : ∀ i, f i < 512) :
    s.fold Nat.xor 0 f < 512 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact Nat.xor_lt_two_pow (n := 9) (hf a) ih

private theorem bits_fold (s : Finset (Fin 281)) (f : Fin 281 → ℕ) :
    bits (s.fold Nat.xor 0 f) = ∑ i ∈ s, bits (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.sum_insert ha, ← ih]
    exact bits_xor _ _

private theorem zmod2_cases (v : ZMod 2) : v = 0 ∨ v = 1 := by
  revert v; decide

theorem syndrome_lt (x : Fin 281 → ZMod 2) : syndrome x < 512 :=
  fold_lt (f := fun i => if x i = 1 then i.val + 1 else 0) fun i => by
    show (if x i = 1 then i.val + 1 else 0) < 512
    split <;> omega

theorem bits_syndrome (x : Fin 281 → ZMod 2) : bits (syndrome x) = syndromeBits x := by
  rw [syndrome, bits_fold, syndromeBits_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_cases (x i) with h | h <;> simp [h]

/-- The syndrome is the integer whose binary digits are `syndromeBits`. -/
theorem testBit_syndrome (x : Fin 281 → ZMod 2) (b : ℕ) :
    (syndrome x).testBit b ↔ ∃ h : b < 9, syndromeBits x ⟨b, h⟩ = 1 := by
  by_cases hb : b < 9
  · have := congrFun (bits_syndrome x) ⟨b, hb⟩
    simp only [bits] at this
    constructor
    · intro h; exact ⟨hb, by rw [← this]; simp [h]⟩
    · rintro ⟨_, h⟩
      rw [← this] at h
      by_contra hc
      simp [hc] at h
  · have h512 : 512 ≤ 2 ^ b :=
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hb) : 2 ^ 9 ≤ 2 ^ b)
    simp [hb, Nat.testBit_eq_false_of_lt ((syndrome_lt x).trans_le h512)]

theorem syndrome_eq_zero_iff (x : Fin 281 → ZMod 2) : syndrome x = 0 ↔ syndromeBits x = 0 := by
  constructor
  · intro h; rw [← bits_syndrome, h, bits_zero]
  · intro h
    exact eq_of_bits_eq (syndrome_lt x) (by norm_num) (by rw [bits_syndrome, h, bits_zero])

/-- (K3) The syndrome of a sum is the XOR of the syndromes. -/
theorem syndrome_add (x y : Fin 281 → ZMod 2) :
    syndrome (x + y) = syndrome x ^^^ syndrome y :=
  eq_of_bits_eq (syndrome_lt _) (Nat.xor_lt_two_pow (n := 9) (syndrome_lt x) (syndrome_lt y))
    (by rw [bits_xor, bits_syndrome, bits_syndrome, bits_syndrome, map_add])

@[simp] theorem syndromeBits_single (i : Fin 281) :
    syndromeBits (Pi.single i 1) = bits (i.val + 1) := by
  rw [syndromeBits_apply]
  simp [Pi.single_apply]

/-- (K3) A single one at index `i` has syndrome its position `i + 1`. -/
theorem syndrome_single (i : Fin 281) : syndrome (Pi.single i 1) = i.val + 1 :=
  eq_of_bits_eq (syndrome_lt _) (by omega) (by rw [bits_syndrome, syndromeBits_single])

/-! ### Parity and data positions -/

/-- Position `i + 1` is a power of two, with the exponent bounded by `9`. -/
def IsParity (i : Fin 281) : Prop := ∃ b : Fin 9, i.val + 1 = 2 ^ b.val

instance : DecidablePred IsParity := fun _ => inferInstanceAs (Decidable (∃ _ : Fin 9, _))

theorem isParity_iff (i : Fin 281) : IsParity i ↔ ∃ b : ℕ, i.val + 1 = 2 ^ b := by
  constructor
  · rintro ⟨b, hb⟩; exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    refine ⟨⟨b, ?_⟩, hb⟩
    by_contra h
    have : 2 ^ 9 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)
    have := i.2
    omega

/-- The index of the parity position `2ᵇ`. -/
def parPos (b : Fin 9) : Fin 281 :=
  ⟨2 ^ b.val - 1, by
    have : 2 ^ b.val ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩

theorem parPos_val_add_one (b : Fin 9) : (parPos b).val + 1 = 2 ^ b.val :=
  Nat.sub_add_cancel Nat.one_le_two_pow

theorem isParity_parPos (b : Fin 9) : IsParity (parPos b) := ⟨b, parPos_val_add_one b⟩

theorem parPos_injective : Function.Injective parPos := by
  intro a b h
  have := parPos_val_add_one a
  rw [h, parPos_val_add_one] at this
  exact Fin.ext (Nat.pow_right_injective le_rfl this).symm

/-- The data indices in increasing order. -/
def dataList : List (Fin 281) := (List.finRange 281).filter fun i => !decide (IsParity i)

theorem dataList_length : dataList.length = 272 := by decide +kernel

theorem dataList_sortedLT : dataList.SortedLT :=
  ((List.sortedLT_finRange 281).pairwise.filter _).sortedLT

/-- The strictly increasing enumeration of the indices whose position is not a power of two. -/
def dataPos (k : Fin 272) : Fin 281 := dataList.get (k.cast dataList_length.symm)

theorem dataPos_strictMono : StrictMono dataPos :=
  fun _ _ h => dataList_sortedLT.strictMono_get ((Fin.cast_lt_cast _).mpr h)

theorem dataPos_injective : Function.Injective dataPos := dataPos_strictMono.injective

theorem mem_dataList_iff (i : Fin 281) : i ∈ dataList ↔ ¬ IsParity i := by
  simp [dataList]

theorem mem_range_dataPos_iff (i : Fin 281) : i ∈ Set.range dataPos ↔ ¬ IsParity i := by
  constructor
  · rintro ⟨k, rfl⟩
    exact (mem_dataList_iff _).mp (List.get_mem dataList (k.cast dataList_length.symm))
  · intro h
    have hm : i ∈ dataList := (mem_dataList_iff i).mpr h
    obtain ⟨k, hk⟩ := List.get_of_mem hm
    exact ⟨k.cast dataList_length, by simpa [dataPos] using hk⟩

/-- The range of `dataPos` is exactly the indices whose position is not a power of two. -/
theorem range_dataPos : Set.range dataPos = {i | ¬ ∃ b : ℕ, i.val + 1 = 2 ^ b} := by
  ext i; simp only [Set.mem_ofPred_eq, mem_range_dataPos_iff, isParity_iff]

theorem not_isParity_dataPos (k : Fin 272) : ¬ IsParity (dataPos k) :=
  (mem_range_dataPos_iff _).mp ⟨k, rfl⟩

theorem dataPos_ne_parPos (k : Fin 272) (b : Fin 9) : dataPos k ≠ parPos b := fun h =>
  not_isParity_dataPos k (h ▸ isParity_parPos b)

open Classical in
/-- (K7) There are 272 positions in `1, …, 281` that are not powers of two. -/
theorem card_data : (Finset.univ.filter fun i : Fin 281 => ¬ ∃ b : ℕ, i.val + 1 = 2 ^ b).card
    = 272 := by
  rw [Finset.filter_congr (q := fun i => ¬ IsParity i) (fun i _ => by rw [isParity_iff])]
  decide +kernel

/-! ### Encoding and decoding -/

/-- The codeword of the `k`-th unit data vector: a one at `dataPos k` and at each parity
position `2ᵇ` such that bit `b` of the position of `dataPos k` is set. -/
def column (k : Fin 272) : Fin 281 → ZMod 2 :=
  Pi.single (dataPos k) 1 + ∑ b : Fin 9, bits ((dataPos k).val + 1) b • Pi.single (parPos b) 1

/-- The systematic encoder: data bit `k` at `dataPos k`, and parity bit at position `2ᵇ` the
XOR of the data bits at positions with bit `b` set (`encode_apply_dataPos`,
`encode_apply_parPos`). -/
def encode : (Fin 272 → ZMod 2) →ₗ[ZMod 2] (Fin 281 → ZMod 2) :=
  ∑ k : Fin 272, (LinearMap.proj k).smulRight (column k)

theorem encode_apply (μ : Fin 272 → ZMod 2) : encode μ = ∑ k, μ k • column k := by
  simp [encode]

theorem column_apply_dataPos (k k' : Fin 272) :
    column k (dataPos k') = if k = k' then 1 else 0 := by
  simp [column, Finset.sum_apply, Pi.single_apply, dataPos_injective.eq_iff, eq_comm,
    dataPos_ne_parPos]

theorem column_apply_parPos (k : Fin 272) (b : Fin 9) :
    column k (parPos b) = bits ((dataPos k).val + 1) b := by
  simp [column, Finset.sum_apply, Pi.single_apply, parPos_injective.eq_iff,
    (dataPos_ne_parPos k b).symm]

theorem encode_apply_dataPos (μ : Fin 272 → ZMod 2) (k : Fin 272) :
    encode μ (dataPos k) = μ k := by
  simp [encode_apply, Finset.sum_apply, column_apply_dataPos]

theorem encode_apply_parPos (μ : Fin 272 → ZMod 2) (b : Fin 9) :
    encode μ (parPos b) = ∑ k, if ((dataPos k).val + 1).testBit b then μ k else 0 := by
  simp [encode_apply, Finset.sum_apply, column_apply_parPos, bits]

theorem syndromeBits_column (k : Fin 272) : syndromeBits (column k) = 0 := by
  have hsum : ∑ b : Fin 9, bits ((dataPos k).val + 1) b • bits ((parPos b).val + 1) =
      bits ((dataPos k).val + 1) := by
    funext c
    simp [parPos_val_add_one, bits_two_pow, Finset.sum_apply, Pi.single_apply]
  rw [column, map_add, map_sum]
  simp only [map_smul, syndromeBits_single, hsum]
  exact vec_add_self _

/-- (K1) Codewords have zero syndrome. -/
theorem syndrome_encode (μ : Fin 272 → ZMod 2) : syndrome (encode μ) = 0 := by
  rw [syndrome_eq_zero_iff, encode_apply, map_sum]
  simp [syndromeBits_column]

/-- Read the 272 data bits of a word. -/
def extract (x : Fin 281 → ZMod 2) : Fin 272 → ZMod 2 := fun k => x (dataPos k)

/-- (K2) Reading the data bits of a codeword recovers the data. -/
theorem extract_encode (μ : Fin 272 → ZMod 2) : extract (encode μ) = μ :=
  funext fun k => encode_apply_dataPos μ k

theorem encode_injective : Function.Injective encode := fun μ ν h => by
  rw [← extract_encode μ, h, extract_encode]

/-- The decoder: flip the bit indexed by the syndrome `s` when `1 ≤ s ≤ 281`, then read the data
bits. -/
def decode (x : Fin 281 → ZMod 2) : Fin 272 → ZMod 2 :=
  let s := syndrome x
  extract (if h : 1 ≤ s ∧ s ≤ 281 then x + Pi.single (⟨s - 1, by omega⟩ : Fin 281) 1 else x)

theorem decode_of_syndrome_eq_zero {x : Fin 281 → ZMod 2} (h : syndrome x = 0) :
    decode x = extract x := by
  simp [decode, h]

theorem decode_of_syndrome_eq {x : Fin 281 → ZMod 2} {i : Fin 281}
    (h : syndrome x = i.val + 1) : decode x = extract (x + Pi.single i 1) := by
  have hi := i.2
  have hs : 1 ≤ syndrome x ∧ syndrome x ≤ 281 := by omega
  simp only [decode]
  split_ifs
  · congr 3
    exact Fin.ext (by simp [h])

/-- (K4) The decoder inverts the encoder. -/
theorem decode_encode (μ : Fin 272 → ZMod 2) : decode (encode μ) = μ := by
  rw [decode_of_syndrome_eq_zero (syndrome_encode μ), extract_encode]

/-- (K5) A single flipped bit, at a data or a parity position, is corrected. -/
theorem decode_single_error (μ : Fin 272 → ZMod 2) (i : Fin 281) :
    decode (encode μ + Pi.single i 1) = μ := by
  have h : syndrome (encode μ + Pi.single i 1) = i.val + 1 := by
    rw [syndrome_add, syndrome_encode, syndrome_single, Nat.zero_xor]
  rw [decode_of_syndrome_eq h, add_assoc, vec_add_self, add_zero, extract_encode]

theorem eq_zero_or_eq_single_of_hammingNorm_le_one {e : Fin 281 → ZMod 2}
    (he : hammingNorm e ≤ 1) : e = 0 ∨ ∃ i, e = Pi.single i 1 := by
  by_cases h0 : e = 0
  · exact .inl h0
  · right
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
    refine ⟨i, funext fun j => ?_⟩
    rw [hammingNorm, Finset.card_le_one] at he
    by_cases hj : j = i
    · subst hj
      rcases zmod2_cases (e j) with h | h
      · exact absurd h hi
      · simp [h]
    · have : e j = 0 := by
        by_contra hj0
        exact hj (he j (by simpa using hj0) i (by simpa using hi))
      simp [this, hj]

/-- (K6) Every error of Hamming weight at most one is corrected. -/
theorem decode_encode_add (μ : Fin 272 → ZMod 2) {e : Fin 281 → ZMod 2}
    (he : hammingNorm e ≤ 1) : decode (encode μ + e) = μ := by
  rcases eq_zero_or_eq_single_of_hammingNorm_le_one he with rfl | ⟨i, rfl⟩
  · rw [add_zero, decode_encode]
  · exact decode_single_error μ i

end EchoOT.BatchOT.Hamming281
