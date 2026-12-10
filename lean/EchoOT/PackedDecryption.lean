module

public import EchoOT.PackedRegev
public import EchoOT.SenderLWE
public import Mathlib.Data.Nat.Bitwise

/-!
# Packed Regev decryption

The decoder rounds to the packed grid. The last-to-zero interval uses its
actual length on the residue circle. Correctness applies to every binary
coin matrix when the integer lifts of the key errors meet the spacing bound.
-/

public section

namespace EchoOT.PackedRegev

open scoped BigOperators Matrix

@[expose] def decodeSymbol (q g : ℕ) (x : ZMod q) : ℕ :=
  let d := q / 2 ^ g
  let last := (2 ^ g - 1) * d
  if q + last ≤ 2 * x.val then 0 else min ((x.val + d / 2) / d) (2 ^ g - 1)

/-- An integer error of magnitude strictly less than half the spacing uniquely
decodes to the transmitted symbol, including at the wrap from zero. -/
theorem decodeSymbol_of_error {q g k : ℕ} [NeZero q] {e : ℤ}
    (hk : k < 2 ^ g) (small : 2 * |e| < (q / 2 ^ g : ℕ)) :
    decodeSymbol q g (((k : ℤ) * (q / 2 ^ g : ℕ) + e : ℤ) : ZMod q) = k := by
  let d := q / 2 ^ g
  let last := (2 ^ g - 1) * d
  let x := (k : ℤ) * (d : ℤ) + e
  have twoPow : 0 < 2 ^ g := by positivity
  have hlast : last + d ≤ q := by
    change (2 ^ g - 1) * d + d ≤ q
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ g), Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hd : 0 < (d : ℤ) := by
    have := abs_nonneg e
    omega
  have epos : 2 * e < (d : ℤ) := by
    have := le_abs_self e
    omega
  have eneg : -(d : ℤ) < 2 * e := by
    have := neg_le_abs e
    omega
  have kd : (k : ℤ) * (d : ℤ) ≤ last := by
    have h : k ≤ 2 ^ g - 1 := by omega
    exact_mod_cast Nat.mul_le_mul_right d h
  have hlast' : (last : ℤ) + (d : ℤ) ≤ q := by exact_mod_cast hlast
  change (if q + last ≤ 2 * (x : ZMod q).val then 0 else
    min (((x : ZMod q).val + d / 2) / d) (2 ^ g - 1)) = k
  have xmod := ZMod.val_intCast (n := q) x
  have x_eq : x = (k : ℤ) * (d : ℤ) + e := rfl
  by_cases hx : 0 ≤ x
  · have xlt : x < (q : ℤ) := by omega
    rw [Int.emod_eq_of_lt hx xlt] at xmod
    have inside : ¬ q + last ≤ 2 * (x : ZMod q).val := by omega
    rw [ite_eq_right inside, Nat.div_eq_of_lt_le (k := k)]
    · exact min_eq_left (by omega)
    · have h : (k : ℤ) * (d : ℤ) ≤ ↑(x : ZMod q).val + ↑(d / 2 : ℕ) := by omega
      exact_mod_cast h
    · have h : ↑(x : ZMod q).val + ↑(d / 2 : ℕ) < ((k : ℤ) + 1) * (d : ℤ) := by
        rw [add_mul, one_mul]
        omega
      exact_mod_cast h
  · have zeroKey : k = 0 := by
      by_contra h
      have hdle : (d : ℤ) ≤ (k : ℤ) * (d : ℤ) := by
        have hk' : (1 : ℤ) ≤ k := by omega
        simpa using mul_le_mul_of_nonneg_right hk' hd.le
      dsimp only [x] at hx
      omega
    have ident : x = e := by simp [x, zeroKey]
    have wrap : 0 ≤ x + (q : ℤ) ∧ x + (q : ℤ) < q := by omega
    have emod : x % (q : ℤ) = x + (q : ℤ) := by
      calc
        _ = (x + (q : ℤ)) % (q : ℤ) := by simp
        _ = _ := Int.emod_eq_of_lt wrap.1 wrap.2
    rw [emod] at xmod
    have outside : q + last ≤ 2 * (x : ZMod q).val := by omega
    rw [ite_eq_left outside, zeroKey]

@[expose] def columnBits {m : ℕ} (g : ℕ) (r : Bits m) (a : ℕ) : Bits g :=
  fun j => if h : a * g + j.val < m then r ⟨_, h⟩ else false

@[expose] def symbol {g : ℕ} (r : Bits g) : ℕ :=
  ∑ j : Fin g, 2 ^ j.val * (if r j then 1 else 0)

private theorem symbol_succ {g : ℕ} (r : Bits (g + 1)) :
    symbol r = (if r 0 then 1 else 0) + 2 * symbol (r ∘ Fin.succ) := by
  simp only [symbol, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
    pow_succ, Finset.mul_sum, Function.comp_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem symbol_lt {g : ℕ} (r : Bits g) : symbol r < 2 ^ g := by
  induction g with
  | zero => simp [symbol]
  | succ g ih =>
    have h := ih (r ∘ Fin.succ)
    rw [symbol_succ, pow_succ]
    cases r 0 <;> simp <;> omega

theorem symbol_testBit {g : ℕ} (r : Bits g) (j : Fin g) : (symbol r).testBit j.val = r j := by
  induction g with
  | zero => exact j.elim0
  | succ g ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [symbol_succ]
      cases r 0 <;> simp [Nat.testBit_zero]
    · rw [symbol_succ, Fin.val_succ, Nat.testBit_succ]
      have div :
          ((if r 0 then 1 else 0) + 2 * symbol (r ∘ Fin.succ)) / 2 =
            symbol (r ∘ Fin.succ) := by
        cases r 0 <;> simp only [Bool.false_eq_true, ite_false, eq_self, ite_true] <;> omega
      rw [div]
      exact ih (r ∘ Fin.succ) j

theorem pack_eq_symbol {q m : ℕ} [Fact q.Prime] (g : ℕ) (r : Bits m) (a : ℕ) :
    pack (F := ZMod q) g (fun j => bit (r j)) a = (symbol (columnBits g r a) : ZMod q) := by
  simp only [pack, symbol, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : a * g + j.val < m
  · simp only [columnBits, dite_eq_left h, bit]
    split <;> simp
  · simp [columnBits, h]

variable {q N n m : ℕ} [Fact q.Prime]

/-- Remove the inner product with the receiver's secret from one column. -/
@[expose] def adjusted {c : ℕ} (secret : SenderLWE.Secret q n) (C : Cipher (ZMod q) n c)
    (a : Fin c) : ZMod q :=
  C.2 a - ∑ j, secret j * C.1 j a

theorem adjusted_encrypt (A : ReceiverPrefix.Setup q N n) (tape : SenderLWE.Tape q N n)
    (g : ℕ) (r : Bits m) (Y : CoinMatrix N (Columns m g)) (a : Fin (Columns m g)) :
    adjusted tape.1 (encrypt A (scale q g) (SenderLWE.normalKey A tape) g r Y) a =
      (∑ i, tape.2 i * bit (Y i a)) + scale q g * pack g (fun j => bit (r j)) a.val := by
  simp only [adjusted, encrypt, SenderLWE.normalKey, Matrix.mulVec, dotProduct, Pi.add_apply,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  have exchange :
      (∑ i : Fin N, (∑ j : Fin n, A i j * tape.1 j) * bit (Y i a)) =
        ∑ j : Fin n, ∑ i : Fin N, tape.1 j * (A i j * bit (Y i a)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [exchange]
  ring

/-- Decode every packed symbol independently from its adjusted residue. -/
@[expose] def decryptSymbols (g : ℕ) (secret : SenderLWE.Secret q n)
    (C : Cipher (ZMod q) n (Columns m g)) : Fin (Columns m g) → ℕ :=
  fun a => decodeSymbol q g (adjusted secret C a)

/-- Correctness for all binary encryption coins given bounded signed lifts of the key errors. -/
theorem decryptSymbols_encrypt (A : ReceiverPrefix.Setup q N n) (tape : SenderLWE.Tape q N n)
    (g B : ℕ) (r : Bits m) (Y : CoinMatrix N (Columns m g)) (lift : Fin N → ℤ)
    (castLift : ∀ i, (lift i : ZMod q) = tape.2 i) (bound : ∀ i, |lift i| ≤ (B : ℤ))
    (spacing : 2 * N * B < q / 2 ^ g) :
    decryptSymbols (m := m) g tape.1 (encrypt A (scale q g) (SenderLWE.normalKey A tape) g r Y) =
      fun a => symbol (columnBits g r a.val) := by
  funext a
  let e : ℤ := ∑ i, if Y i a then lift i else 0
  have cast_e : (e : ZMod q) = ∑ i, tape.2 i * bit (Y i a) := by
    simp only [e, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by cases Y i a <;> simp [bit, castLift i]
  have abs_e : |e| ≤ (N : ℤ) * B := calc
    _ ≤ ∑ i : Fin N, |if Y i a then lift i else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, (B : ℤ) := Finset.sum_le_sum fun i _ => by
      cases h : Y i a
      · simp
      · simpa [h] using bound i
    _ = _ := by simp
  have small : 2 * |e| < (q / 2 ^ g : ℕ) := by
    have hs : (2 : ℤ) * N * B < ((q / 2 ^ g : ℕ) : ℤ) := by exact_mod_cast spacing
    linarith
  simp only [decryptSymbols, adjusted_encrypt, ← cast_e, pack_eq_symbol]
  convert decodeSymbol_of_error (symbol_lt (columnBits g r a.val)) small using 2
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, scale]
  ring

theorem columnIndex {g m : ℕ} (hg : 0 < g) (j : Fin m) :
    j.val / g < Columns m g := by
  unfold Columns
  apply (Nat.div_lt_iff_lt_mul hg).2
  rw [Nat.mul_comm ((m + g - 1) / g)]
  have count := Nat.mod_add_div (m + g - 1) g
  have rest := Nat.mod_lt (m + g - 1) hg
  have valid := j.isLt
  omega

/-- Reassemble the original little-endian bits, omitting the padding of the last column. -/
@[expose] def decrypt (g : ℕ) (hg : 0 < g) (secret : SenderLWE.Secret q n)
    (C : Cipher (ZMod q) n (Columns m g)) : Bits m :=
  let decoded := Vector.ofFn (decryptSymbols (m := m) g secret C)
  fun j => (decoded[j.val / g]'(columnIndex hg j)).testBit (j.val % g)

theorem decrypt_encrypt (A : ReceiverPrefix.Setup q N n) (tape : SenderLWE.Tape q N n)
    (g B : ℕ) (hg : 0 < g) (r : Bits m) (Y : CoinMatrix N (Columns m g)) (lift : Fin N → ℤ)
    (castLift : ∀ i, (lift i : ZMod q) = tape.2 i) (bound : ∀ i, |lift i| ≤ (B : ℤ))
    (spacing : 2 * N * B < q / 2 ^ g) :
    decrypt g hg tape.1 (encrypt A (scale q g) (SenderLWE.normalKey A tape) g r Y) = r := by
  funext j
  simp only [decrypt, Vector.getElem_ofFn, decryptSymbols_encrypt A tape g B r Y lift castLift bound spacing]
  rw [← show (⟨j.val % g, Nat.mod_lt _ hg⟩ : Fin g).val = j.val % g from rfl]
  rw [symbol_testBit]
  have pos : j.val / g * g + j.val % g = j.val := by
    simpa only [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div j.val g
  cases j with
  | mk j valid => simp [columnBits, pos, valid]

open Cslib Cslib.Probability

/-- Every sampled normal tape inherits the coordinate support of the actual LWE error PMF. -/
theorem tapeError_mem_support (noise : PMF (ZMod q)) (tape : SenderLWE.Tape q N n)
    (sampled : tape ∈ (SenderLWE.tapeLaw noise).support) (i : Fin N) :
    tape.2 i ∈ noise.support := by
  rw [SenderLWE.tapeLaw, PMF.mem_support_bind_iff] at sampled
  obtain ⟨s, _, hs⟩ := sampled
  rw [PMF.mem_support_map_iff] at hs
  obtain ⟨e, he, ht⟩ := hs
  rw [← congrArg Prod.snd ht]
  exact (PMF.mem_support_pi_iff _ _).1 he i

/-- Exact decryption under the actual LWE tape law with bounded signed support. -/
theorem decrypt_encrypt_of_support (noise : PMF (ZMod q))
    (A : ReceiverPrefix.Setup q N n) (tape : SenderLWE.Tape q N n)
    (sampled : tape ∈ (SenderLWE.tapeLaw noise).support) (g B : ℕ) (hg : 0 < g)
    (supported : ∀ x ∈ noise.support, ∃ z : ℤ, (z : ZMod q) = x ∧ |z| ≤ (B : ℤ))
    (spacing : 2 * N * B < q / 2 ^ g) (r : Bits m) (Y : CoinMatrix N (Columns m g)) :
    decrypt g hg tape.1 (encrypt A (scale q g) (SenderLWE.normalKey A tape) g r Y) = r := by
  choose lift castLift bound using fun i => supported (tape.2 i) (tapeError_mem_support noise tape sampled i)
  exact decrypt_encrypt A tape g B hg r Y lift castLift bound spacing

end EchoOT.PackedRegev
