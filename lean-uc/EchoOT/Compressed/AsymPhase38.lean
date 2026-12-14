import EchoOT.Compressed.AsymRegev38

/-! # Exact Regev phase recovery for bounded signed noise -/
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

noncomputable section
namespace EchoOT.BatchOT.FS.Growing38.Regev
open Finset
open scoped BigOperators

private def quarter (k : ℕ) := 256 * (2 ^ Nat.clog 2 (n k + 1)) ^ 4

private theorem modulus_eq (k : ℕ) : 2 ^ width k = 4 * quarter k := by
  unfold width quarter
  rw [pow_add, Nat.mul_comm 4 (Nat.clog 2 (n k + 1)), pow_mul]
  ring

theorem noiseBudget_lt_quarter (k : ℕ) :
    samples k * (4 * (k + 1)^2 + 3) < 2 ^ width k / 4 := by
  let l := Nat.clog 2 (n k + 1)
  let t : ℕ := 2 ^ l
  have ht : 0 < t := Nat.pow_pos (by decide)
  have hl : l ≤ t := Nat.lt_two_pow_self.le
  have hk : n k + 1 ≤ t := Nat.le_pow_clog Nat.one_lt_two _
  have hn : k + 1 ≤ t := by unfold n at hk; omega
  have hb : width k ≤ 10 + 4 * t := by unfold width; change 10 + 4 * l ≤ _; omega
  have hs : samples k ≤ t * (10 + 4 * t) + 4 * t :=
    Nat.add_le_add (Nat.mul_le_mul hk hb) (Nat.mul_le_mul_left 4 hn)
  have ht₂ : t ≤ t ^ 2 := by
    have hm := Nat.mul_le_mul_left t (show 1 ≤ t by omega)
    simpa only [Nat.mul_one, pow_two] using hm
  have hrows : samples k ≤ 18 * t ^ 2 := hs.trans (by nlinarith)
  have hscale : 4 * (k + 1)^2 + 3 ≤ 7 * t^2 := by
    have hpow : (k + 1)^2 ≤ t^2 := Nat.pow_le_pow_left hn 2
    nlinarith
  rw [modulus_eq, show (4 * quarter k) / 4 = quarter k by omega]
  calc
    _ ≤ (18 * t^2) * (7 * t^2) := Nat.mul_le_mul hrows hscale
    _ = 126 * t^4 := by ring
    _ < quarter k := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos ht)

theorem samples_lt_quarter (k : ℕ) : samples k < 2 ^ width k / 4 :=
  (Nat.le_mul_of_pos_right _ (by omega)).trans_lt (noiseBudget_lt_quarter k)

private theorem sum_modEq {m : ℕ} {S : Finset ℕ} {f g : ℕ → ℕ}
    (h : ∀ i ∈ S, f i ≡ g i [MOD m]) :
    (∑ i ∈ S, f i) ≡ (∑ i ∈ S, g i) [MOD m] := by
  induction S using Finset.induction_on with
  | empty => exact Nat.ModEq.rfl
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

private theorem sum_modEq_int {m : ℤ} {S : Finset ℕ} {f g : ℕ → ℤ}
    (h : ∀ i ∈ S, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ S, f i) ≡ (∑ i ∈ S, g i) [ZMOD m] := by
  induction S using Finset.induction_on with
  | empty => exact Int.ModEq.rfl
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

private theorem readPhase (g x b : ℕ) (noise : ℤ)
    (he : |noise| < (g : ℤ)) (hb : b < 2)
    (hx : (x : ℤ) ≡ noise + (b : ℤ) * (2 * (g : ℤ)) + (g : ℤ) [ZMOD ((4 * g : ℕ) : ℤ)]) :
    decide ((4 * g) / 2 - 1 < x % (4 * g)) = decide (b = 1) := by
  rw [show (4 * g) / 2 = 2 * g by omega]
  let shifted : ℤ := noise + (b : ℤ) * (2 * (g : ℤ)) + (g : ℤ)
  have hnoise := abs_lt.mp he
  have hbit : b = 0 ∨ b = 1 := by omega
  have hr : 0 ≤ shifted ∧ shifted < ((4 * g : ℕ) : ℤ) := by
    rcases hbit with rfl | rfl <;> dsimp [shifted] <;> omega
  have hd : ((x % (4 * g) : ℕ) : ℤ) = shifted := by
    rw [Int.natCast_emod, hx.eq, Int.emod_eq_of_lt hr.1 hr.2]
  generalize x % (4 * g) = d at hd ⊢
  have ht : (2 * g - 1 < d) ↔ b = 1 := by
    rcases hbit with rfl | rfl <;> dsimp [shifted] at hd <;> omega
  simp only [ht]

/-- Binary Regev decryption is exact for every bounded signed noise vector and binary subset. -/
theorem phase (k : ℕ) (A : ℕ → ℕ → ℕ) (s : ℕ → ℕ) (e : ℕ → ℤ) (r : ℕ → ℕ) (b : ℕ)
    (he : ∀ i ∈ range (samples k), |e i| ≤ 4 * ((k : ℤ) + 1)^2 + 3)
    (hr : ∀ i ∈ range (samples k), r i ≤ 1) (hb : b < 2) :
    let q : ℕ := 2 ^ width k
    let pk := fun i => ((∑ j ∈ range (n k), A i j * s j) + (e i % (q : ℤ)).toNat) % q
    let u := fun j => (∑ i ∈ range (samples k), A i j * r i) % q
    let v := ((∑ i ∈ range (samples k), pk i * r i) + b * (q / 2)) % q
    decide (q / 2 - 1 < (v + q + q / 4 - (∑ j ∈ range (n k), s j * u j) % q) % q) =
      decide (b = 1) := by
  intro q pk u v
  let c := (∑ j ∈ range (n k), s j * u j) % q
  let encError := fun i => (e i % (q : ℤ)).toNat
  let encNoise := ∑ i ∈ range (samples k), encError i * r i
  let noise : ℤ := ∑ i ∈ range (samples k), e i * (r i : ℤ)
  let signal := ∑ j ∈ range (n k), s j * (∑ i ∈ range (samples k), A i j * r i)
  have hq : 0 < q := Nat.pow_pos (by decide)
  have hc : c < q := Nat.mod_lt _ hq
  have hn : |noise| ≤ (samples k : ℤ) * (4 * ((k : ℤ) + 1)^2 + 3) := by
    calc
      _ ≤ ∑ i ∈ range (samples k), |e i * (r i : ℤ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range (samples k), (4 * ((k : ℤ) + 1)^2 + 3) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        have hri : (r i : ℤ) ≤ 1 := by exact_mod_cast hr i hi
        exact (mul_le_mul_of_nonneg_left hri (abs_nonneg _)).trans (by simpa using he i hi)
      _ = _ := by simp
  have hcomm :
      (∑ i ∈ range (samples k), ((∑ j ∈ range (n k), A i j * s j) + encError i) * r i) =
        signal + encNoise := by
    simp only [signal, encNoise, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hmod (x : ℕ) : x % q ≡ x [MOD q] := Nat.mod_mod _ _
  have hu : c ≡ signal [MOD q] :=
    (hmod _).trans (sum_modEq fun j _ => (hmod _).mul_left (s j))
  have hv : v ≡ signal + encNoise + b * (q / 2) [MOD q] := by
    rw [← hcomm]
    exact (hmod _).trans ((sum_modEq fun i _ => (hmod _).mul_right (r i)).add_right _)
  have hsub : c ≤ v + q + q / 4 := by omega
  have hphase : v + q + q / 4 - c ≡ encNoise + b * (q / 2) + q / 4 [MOD q] := by
    apply Nat.ModEq.add_right_cancel' c
    rw [Nat.sub_add_cancel hsub]
    have h0 : q ≡ 0 [MOD q] := by simp [Nat.ModEq]
    have ht := ((hv.trans ((hu.symm.add_right encNoise).add_right _)).add h0).add_right (q / 4)
    convert ht using 1
    omega
  have henc : (encNoise : ℤ) ≡ noise [ZMOD (q : ℤ)] := by
    dsimp only [encNoise, noise]
    push_cast
    refine sum_modEq_int fun i _ => (?_ : (encError i : ℤ) ≡ e i [ZMOD (q : ℤ)]).mul_right _
    dsimp only [encError]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))]
    exact Int.mod_modEq _ _
  have hsigned :
      ((v + q + q / 4 - c : ℕ) : ℤ) ≡ noise + (b : ℤ) * (q / 2 : ℕ) + (q / 4 : ℕ)
        [ZMOD (q : ℤ)] := by
    refine (Int.natCast_modEq_iff.mpr hphase).trans ?_
    push_cast
    exact (henc.add_right _).add_right _
  have hbound : (samples k : ℤ) * (4 * ((k : ℤ) + 1)^2 + 3) < (q / 4 : ℕ) := by
    exact_mod_cast noiseBudget_lt_quarter k
  have hfit : |noise| < (q / 4 : ℕ) := hn.trans_lt hbound
  change decide (q / 2 - 1 < (v + q + q / 4 - c) % q) = _
  have hq' : q = 4 * quarter k := modulus_eq k
  let x := v + q + q / 4 - c
  change decide (q / 2 - 1 < x % q) = _
  change (x : ℤ) ≡ _ [ZMOD (q : ℤ)] at hsigned
  rw [hq'] at hfit hsigned ⊢
  have hq₂ : (4 * quarter k) / 2 = 2 * quarter k := by omega
  have hq₄ : (4 * quarter k) / 4 = quarter k := by omega
  rw [hq₄] at hfit hsigned
  rw [hq₂, Int.natCast_mul] at hsigned
  exact readPhase _ _ _ _ hfit hb hsigned

end EchoOT.BatchOT.FS.Growing38.Regev
