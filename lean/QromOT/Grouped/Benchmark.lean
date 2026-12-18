import QromOT.Grouped.FSBank
import QromOT.Regev.FSCount

/-! # Finite Fiat–Shamir counts for the two four-way layouts

We keep the actual 272-bit challenge and 416-bit digest widths. Both
union bounds count arbitrary decoded labels, including inconsistent ones.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape
open General.Realization.AsymFS
open scoped Classical
set_option maxRecDepth 10000
set_option exponentiation.threshold 400000
set_option maxHeartbeats 800000

namespace Benchmark
variable {P : Params}

/-- Sizes relevant to this comparison alone. -/
structure Sizes (S : Shape P) (D : P.Sound) (groups words checks : ℕ) : Prop where
  groups_eq : Fintype.card S.G = groups
  branches : Fintype.card S.A = 4
  width : Fintype.card S.I = 2
  salt : Fintype.card P.Salt = 2^272
  labels : Fintype.card P.L = 2^272
  challenge : Fintype.card P.Seed = 2^272
  digest : P.wb = 416
  packed : D.k = words
  tests : D.m = checks

def budget {seeds digests shapes : ℕ} (hs : seeds = 2^272) (hd : digests = 2^416)
    (hp : shapes ≤ 2^348432) : CountBudget 252 seeds digests shapes where
  sliceNum := 1
  sliceDen := 2^256
  seedCutoff := 2^19 - 1
  seedMoment := 393216
  digestCutoff := 2^164
  digestMoment := 393216
  sliceNum_pos := by decide
  seedCutoff_pos := by decide
  seedSlack := by rw [hs]; decide
  seedUnion := by
    refine (Nat.mul_le_mul_left _ hp).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  digestSlack := by rw [hs,hd]; decide
  digestUnion := by
    rw [hd]
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)).trans ?_
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  density := by rw [hd]; decide

variable {S : Shape P} {D : P.Sound} {g k m : ℕ}

theorem patterns (a : Sizes S D g k m) (hg : g ≤ 160) :
    Fintype.card S.Pattern ≤ 2^348432 := by
  simp only [Pattern, Fintype.card_prod, Fintype.card_fun, a.salt, a.groups_eq, a.width,
    a.branches, a.labels, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

/-- The precise integer inequalities for the two Reed–Solomon schedules. -/
theorem room (h : (g,k,m) = (96,3,3456) ∨ (g,k,m) = (160,5,4864)) :
    g ≤ 160 ∧ 2^257 * (g * Nat.choose (2^2) 2) ≤ 2^271 ∧
      2^257 * (Nat.choose (4^g) 2 * 7^(m-2*(k-1))) ≤ 8^(m-2*(k-1)) := by
  have step : ∀ n : ℕ, Nat.choose n 2 ≤ n^2 := fun n => Nat.choose_le_pow _ _
  simp only [Prod.mk.injEq] at h
  refine ⟨by omega, ?_, (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (step _))).trans ?_⟩
  all_goals rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide

/-- Both finite budgets supply the bad-slice estimate required by the global theorem. -/
def counts (a : Sizes S D g k m)
    (h : (g,k,m) = (96,3,3456) ∨ (g,k,m) = (160,5,4864)) :
    CountBudget 252 (Fintype.card P.Seed) (Fintype.card (Dig P)) (Fintype.card S.Pattern) :=
  budget a.challenge (by
    let e : BitVec P.wb ≃ Fin (2^P.wb) := Equiv.ofBijective BitVec.toFin
      ⟨BitVec.toFin_injective,fun i => ⟨⟨i⟩,rfl⟩⟩
    unfold Dig
    rw [Fintype.card_congr e,Fintype.card_fin,a.digest]) (patterns a (room h).1)

theorem rate (a : Sizes S D g k m)
    (h : (g,k,m) = (96,3,3456) ∨ (g,k,m) = (160,5,4864)) (v : S.Pattern) :
    (counts a h).sliceDen * (Finset.univ.filter (badSlice v)).card ≤
      (counts a h).sliceNum * Fintype.card (CheckSlice P) := by
  change 2^256 * _ ≤ 1 * _
  rw [one_mul]
  obtain ⟨-,ht,hc⟩ := room h
  apply Shape.rate D 252
  · have hk := Separation.card_ker P.π D.pi_surjective
    rw [a.labels] at hk
    rw [a.groups_eq, a.width]
    exact ht.trans (by omega)
  · rw [Fintype.card_fun,a.groups_eq,a.branches,a.tests,a.packed]
    exact hc

end Benchmark
end QromOT.BatchOT.Grouped.Shape
