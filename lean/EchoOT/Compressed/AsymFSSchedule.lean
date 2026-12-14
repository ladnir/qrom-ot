module

public import EchoOT.Compressed.AsymFSCount

/-! # An explicit Fiat–Shamir width and moment schedule -/

@[expose] public section
namespace EchoOT.BatchOT.General.Realization.AsymFS

private theorem room (n : ℕ) : 3 * n + 4 ≤ 2^(n+3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 3 = (n + 3) + 1 by omega, pow_succ]
    omega

private theorem seedRoom (n : ℕ) : n ≤ 2^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n + 1 + 1 = (n + 1) + 1 by omega, pow_succ]
    have h : 0 < (2:ℕ)^(n+1) := by positivity
    omega

/-- Equal seed and digest widths suffice. The extra bits depend on the log of
the number of possible label shapes. Each ordinary slice needs rate at most
2^-(sec+4). The widths and chosen moments are linear in the two inputs. -/
def dyadicBudget (sec shapeBits shapes : ℕ) (hshape : shapes ≤ 2^shapeBits) :
    CountBudget sec (2^(sec + (sec + shapeBits + 4))) (2^(sec + (sec + shapeBits + 4))) shapes := by
  let a := sec + shapeBits
  change CountBudget sec (2^(sec + (a+4))) (2^(sec + (a+4))) shapes
  refine {
    sliceNum := 1
    sliceDen := 2^(sec+4)
    seedCutoff := 2^(a+2)
    seedMoment := a
    digestCutoff := 2^(a+4)
    digestMoment := sec + (a+4) + a
    sliceNum_pos := by decide
    seedCutoff_pos := by positivity
    seedSlack := ?_
    seedUnion := ?_
    digestSlack := ?_
    digestUnion := ?_
    density := ?_ }
  · calc
      _ = 2^(sec + (a+4) + 1) := by rw [mul_one, pow_succ']
      _ = 2^(a+1) * 2^(sec+4) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        rw [show a+2 = (a+1)+1 by omega, pow_succ]
        have hr := seedRoom a
        omega
  · simpa only [a, ← pow_add] using Nat.mul_le_mul_left (2^sec) hshape
  · calc
      _ = 2^(a+3) * 2^(sec + (a+4)) := by
        rw [pow_succ' (2:ℕ) (a+2)]
        ac_rfl
      _ ≤ _ := by
        apply Nat.mul_le_mul_right
        rw [pow_succ (2:ℕ) (a+3)]
        have hr := room a
        have hsa : sec ≤ a := by dsimp [a]; omega
        omega
  · calc
      _ ≤ 2^sec * (2^(sec + (a+4)) * 2^shapeBits) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hshape)
      _ = 2^(sec + (a+4) + a) := by rw [← pow_add, ← pow_add]; congr 1; dsimp [a]; omega
  · rw [← pow_add, Nat.add_comm]

/-- Transport the schedule to finite domains with the specified cardinalities. -/
def dyadicBudgetFor (sec shapeBits : ℕ) {seeds digests shapes : ℕ}
    (hseed : seeds = 2^(sec + (sec + shapeBits + 4)))
    (hdigest : digests = 2^(sec + (sec + shapeBits + 4)))
    (hshape : shapes ≤ 2^shapeBits) : CountBudget sec seeds digests shapes := by
  subst seeds
  subst digests
  exact dyadicBudget sec shapeBits shapes hshape

@[simp] theorem dyadicBudgetFor_sliceNum (sec shapeBits : ℕ) {seeds digests shapes : ℕ}
    (hseed : seeds = 2^(sec + (sec + shapeBits + 4)))
    (hdigest : digests = 2^(sec + (sec + shapeBits + 4)))
    (hshape : shapes ≤ 2^shapeBits) :
    (dyadicBudgetFor sec shapeBits hseed hdigest hshape).sliceNum = 1 := by
  subst seeds
  subst digests
  rfl

@[simp] theorem dyadicBudgetFor_sliceDen (sec shapeBits : ℕ) {seeds digests shapes : ℕ}
    (hseed : seeds = 2^(sec + (sec + shapeBits + 4)))
    (hdigest : digests = 2^(sec + (sec + shapeBits + 4)))
    (hshape : shapes ≤ 2^shapeBits) :
    (dyadicBudgetFor sec shapeBits hseed hdigest hshape).sliceDen = 2^(sec+4) := by
  subst seeds
  subst digests
  rfl

/-- Six remaining checks per bit of the union bound suffice for grid
separation, since 2 · 7⁶ ≤ 8⁶. -/
theorem separationRoom (sec rows checks : ℕ) (h : 6 * (sec + 5 + 2*rows) ≤ checks) :
    2^(sec+5) * (Nat.choose (2^rows) 2 * 7^checks) ≤ 8^checks := by
  let u := sec + 5 + 2*rows
  let l := checks - 6*u
  have he : checks = 6*u + l := by dsimp [u, l]; omega
  calc
    _ ≤ 2^(sec+5) * ((2^rows)^2 * 7^checks) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _))
    _ = (2*7^6)^u * 7^l := by
      rw [← pow_mul, ← mul_assoc, ← pow_add, show rows * 2 = 2*rows by omega]
      change 2^u * 7^checks = (2*7^6)^u * 7^l
      rw [he, pow_add (7:ℕ) (6*u) l, pow_mul (7:ℕ) 6 u, mul_pow, mul_assoc]
    _ ≤ (8^6)^u * 8^l :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2*7^6 ≤ 8^6) _)
        (Nat.pow_le_pow_left (by decide : 7 ≤ 8) _)
    _ = _ := by rw [← pow_mul (8:ℕ) 6 u, ← pow_add (8:ℕ) (6*u) l, ← he]

end EchoOT.BatchOT.General.Realization.AsymFS
