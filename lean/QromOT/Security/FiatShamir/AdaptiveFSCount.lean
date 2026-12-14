module

public import QromOT.Security.FiatShamir.AdaptiveFS
public import QromOT.Concrete.FiatShamirGrid
public import Mathlib.Data.Nat.Choose.Bounds

/-! # Counting bad Fiat–Shamir challenges over independent oracle slices -/

public section
namespace QromOT.BatchOT.FS

open Finset
open scoped Classical BigOperators

/-- A random function has at least t bad coordinates only if it has at least
choose(t,k) distinct k-subsets of bad coordinates. The predicate may differ by coordinate.
All arithmetic is in counts, so the bound also covers empty events. -/
theorem tableTail {I O : Type} [Fintype I] [Fintype O] (bad : I → O → Prop)
    (t k c d : ℕ)
    (rate : ∀ i, d * (univ.filter (bad i)).card ≤ c * Fintype.card O) :
    (univ.filter (fun H : I → O => t ≤ (univ.filter (fun i => bad i (H i))).card)).card *
        t.choose k * d^k ≤ (Fintype.card I).choose k * c^k * Fintype.card (I → O) := by
  classical
  let hits (H : I → O) := univ.filter (fun i => bad i (H i))
  let sets := (univ : Finset I).powersetCard k
  let cyl (J : Finset I) := univ.filter fun H : I → O => ∀ i ∈ J, bad i (H i)
  have cylBound (J) (hJ : J ∈ sets) : (cyl J).card * d^k ≤ c^k * Fintype.card (I → O) := by
    have h := CheckCode.card_pi_avoid_le (Ω := fun _ : I => O) J
      (fun i v => ¬bad i v) (c := c) (d := d) (by simpa using fun i (_ : i ∈ J) => rate i)
    simpa [cyl, (mem_powersetCard.mp hJ).2, Fintype.card_fun] using h
  have count (H : I → O) : ((hits H).card).choose k =
      ∑ J ∈ sets, if H ∈ cyl J then 1 else 0 := by
    rw [← card_powersetCard, sum_boole]
    congr 1
    ext J
    simp [sets, cyl, hits, mem_powersetCard, and_comm, subset_iff]
  let exc := univ.filter (fun H : I → O => t ≤ (hits H).card)
  have hlow : exc.card * t.choose k ≤ ∑ H : I → O, ((hits H).card).choose k := calc
    _ = ∑ H : I → O, if t ≤ (hits H).card then t.choose k else 0 := by rw [← sum_filter]; simp [exc]
    _ ≤ _ := sum_le_sum fun H _ => by split_ifs with h; exact Nat.choose_le_choose _ h; exact Nat.zero_le _
  calc
    _ ≤ (∑ H : I → O, ((hits H).card).choose k) * d^k := Nat.mul_le_mul_right _ hlow
    _ = ∑ J ∈ sets, (cyl J).card * d^k := by
      simp_rw [count]
      rw [sum_comm, sum_mul]
      simp
    _ ≤ ∑ _J ∈ sets, c^k * Fintype.card (I → O) := sum_le_sum fun J hJ => cylBound J hJ
    _ = _ := by simp [sets, mul_assoc]


/-- Integer form of the factorial-moment tail: a moment of order k saves R^k
when the mean times R is bounded by the smallest factor of the falling factorial. -/
theorem tableTailPower {I O : Type} [Fintype I] [Fintype O] (bad : I → O → Prop)
    (t k c d R : ℕ) (hc : 0 < Fintype.card I * c)
    (rate : ∀ i, d * (univ.filter (bad i)).card ≤ c * Fintype.card O)
    (slack : R * (Fintype.card I * c) ≤ (t + 1 - k) * d) :
    (univ.filter (fun H : I → O => t ≤ (univ.filter (fun i => bad i (H i))).card)).card *
      R^k ≤ Fintype.card (I → O) := by
  let E := (univ.filter (fun H : I → O => t ≤ (univ.filter (fun i => bad i (H i))).card)).card
  let N := Fintype.card I
  let M := Fintype.card (I → O)
  change E * R^k ≤ M
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hc k)
  calc
    E * R^k * (N*c)^k = E * (R*(N*c))^k := by rw [mul_assoc, ← mul_pow]
    _ ≤ E * ((t+1-k)*d)^k := by gcongr
    _ ≤ E * (k.factorial * t.choose k) * d^k := by
      rw [mul_pow, ← Nat.descFactorial_eq_factorial_mul_choose, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_sub_le_descFactorial _ _))
    _ = k.factorial * (E * t.choose k * d^k) := by ring
    _ ≤ k.factorial * (N.choose k * c^k * M) :=
      Nat.mul_le_mul_left _ (tableTail bad t k c d rate)
    _ = M * (N.descFactorial k * c^k) := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ M * (N*c)^k := by rw [mul_pow]; gcongr; exact Nat.descFactorial_le_pow _ _


/-- Identify a filtered cardinality with the size of its subtype. -/
theorem predCount {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p] :
    (univ.filter p).card = Nat.card {x // p x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
abbrev GridCoin := Separation.Coins Field64.F64 Label 3200
abbrev Slice := (LinearMap.ker pi0) × GridCoin

/-- A bad challenge for the corrupt-sender structural argument. The tag bits sent
on the wire can be chosen arbitrarily after the sender computes the challenge. -/
@[expose] def structurallyBad (c D : Fin 169 → Label) (ω : Slice) : Prop :=
  let D' := fun i => D i + (ω.1 : Label)
  (∃ i, D' i = 0) ∨ ∃ b b', NeedsSeparation pi0 D' b b' ∧
    ¬ Separated pi0 (Separation.col Field64.pack169 point ω.2.1) ω.2.2 c D' b b'

private theorem congrRate {X : Type} {f₁ f₂ : Fintype X} {p q : X → Prop}
    [d₁ : DecidablePred p] [d₂ : DecidablePred q] {d n : ℕ}
    (h : d * ((@Finset.univ X f₁).filter p).card ≤ n * @Fintype.card X f₁)
    (he : ∀ x, p x ↔ q x) : d * ((@Finset.univ X f₂).filter q).card ≤ n * @Fintype.card X f₂ := by
  cases Subsingleton.elim f₂ f₁
  have hp : p = q := funext fun x => propext (he x)
  subst q
  cases Subsingleton.elim d₂ d₁
  exact h

/-- Rescale a counting bound to a common denominator. -/
theorem rescale {v N M a b : ℕ} (hv : 0 < v) (h : N*v ≤ a*M) (h' : b*a ≤ v) :
    b*N ≤ M := by
  apply Nat.le_of_mul_le_mul_right _ hv
  calc
    _ = b*(N*v) := by ring
    _ ≤ b*(a*M) := Nat.mul_le_mul_left _ h
    _ ≤ _ := by rw [← mul_assoc, mul_comm M]; exact Nat.mul_le_mul_right _ h'

/-- Combine a bad first coordinate with a conditional bound on each remaining slice. -/
theorem orSlice {G O : Type} [Fintype G] [Fintype O] (Z : G → Prop)
    (B : G → O → Prop) [DecidablePred Z] [∀ g, DecidablePred (B g)] (d a : ℕ) (hZ : d * (univ.filter Z).card ≤ a * Fintype.card G)
    (hB : ∀ g, d * (univ.filter (B g)).card ≤ Fintype.card O) :
    d * (univ.filter (fun w : G × O => Z w.1 ∨ B w.1 w.2)).card ≤
      (a+1) * Fintype.card (G × O) := by
  classical
  let zset := (univ.filter Z) ×ˢ (univ : Finset O)
  let bset := univ.filter fun w : G × O => B w.1 w.2
  have sub : univ.filter (fun w : G × O => Z w.1 ∨ B w.1 w.2) ⊆ zset ∪ bset := by
    rintro ⟨g,w⟩ h
    rcases (mem_filter.mp h).2 with h | h
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, mem_univ _⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hb : d * bset.card ≤ Fintype.card (G × O) := calc
    _ = ∑ g, d * (univ.filter (B g)).card := by
      simp only [bset, card_filter, Fintype.sum_prod_type, mul_sum]
    _ ≤ ∑ _g : G, Fintype.card O := sum_le_sum fun g _ => hB g
    _ = _ := by simp [Fintype.card_prod]
  have hz : d * zset.card ≤ a * Fintype.card (G × O) := by
    simpa only [zset, card_product, card_univ, Fintype.card_prod, mul_assoc] using
      Nat.mul_le_mul_right (Fintype.card O) hZ
  exact (Nat.mul_le_mul_left d ((card_le_card sub).trans (card_union_le ..))).trans (by
    rw [mul_add, add_mul, one_mul]; exact Nat.add_le_add hz hb)
set_option maxRecDepth 16000 in
set_option exponentiation.threshold 4096 in
/-- A single uniform seed slice is structurally bad with probability at most 339/2^272. -/
theorem sliceRate (c D : Fin 169 → Label) :
    2^272 * (univ.filter (structurallyBad c D)).card ≤ 339 * Fintype.card Slice := by
  classical
  let Z (g : LinearMap.ker pi0) := ∃ i, D i + (g : Label) = 0
  let B (g : LinearMap.ker pi0) (w : GridCoin) := ∃ b b',
    NeedsSeparation pi0 (fun i => D i + (g : Label)) b b' ∧
      ¬ Separated pi0 (Separation.col Field64.pack169 point w.1) w.2 c (fun i => D i + (g : Label)) b b'
  have small {a n x y : ℕ} (h : x * y ≤ a*n) (red : 2^278 * a < y) (hy : 0 < y) :
      2^272 * x ≤ n := by
    apply rescale hy h
    exact (Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by decide : 272 ≤ 278))).trans red.le
  have hs (g) : 2^272 * (univ.filter (B g)).card ≤ Fintype.card GridCoin := by
    have h := fixedBody c (fun i => D i + (g : Label))
    rw [Fintype.card_fin, show 3200 - 2*(3-1) = 3196 from rfl] at h
    have z := @small _ _ _ _ h separationNumerator (Nat.pow_pos (by decide : 0 < 8))
    simpa only [B, GridCoin] using z
  have zcard : 2^272 * (univ.filter Z).card ≤ 338 * Fintype.card (LinearMap.ker pi0) := by
    rw [Profile.card_ker_pi0]
    calc
      _ ≤ 2^272 * 169 := Nat.mul_le_mul_left _ (Profile.zero_difference_272 D)
      _ = _ := by decide +kernel
  have ho := orSlice (G := LinearMap.ker pi0) (O := GridCoin) Z B (2^272) 338 (by simpa only [Z] using zcard) (by simpa only [B] using hs)
  exact congrRate (p := fun w : Slice => Z w.1 ∨ B w.1 w.2) (q := structurallyBad c D) ho (fun _ => Iff.rfl)

noncomputable local instance labelDecEq : DecidableEq Label := Classical.decEq _
abbrev LabelPairs := (Fin 169 → Label) × (Fin 169 → Label)

set_option exponentiation.threshold 92500 in
/-- For one salt and one pair of effective label vectors, count seed tables with
at least 29,348 bad seeds. All entries are sampled before a packet is selected. -/
theorem seedCount {I O : Type} [Fintype I] [Fintype O] (bad : O → Prop)
    (size : Fintype.card I = 2^272)
    (rate : 2^272 * (univ.filter bad).card ≤ 339 * Fintype.card O) :
    (univ.filter fun T : I → O =>
      29348 ≤ (univ.filter fun r => bad (T r)).card).card * 2^92500 ≤ Fintype.card (I → O) := by
  have h := tableTailPower (fun (_ : I) v => bad v)
    29348 18500 339 (2^272) 32 (by rw [size]; positivity)
    (fun _ => rate) (by rw [size]; decide +kernel)
  have he : (32:ℕ)^18500 = 2^92500 := (pow_mul 2 5 18500).symm
  rw [he] at h
  exact h
/-- Union bound without an independence assumption on the exceptional events. -/
theorem unionCount {I X : Type} [Fintype I] [Fintype X] (bad : I → X → Prop)
    [∀ i, DecidablePred (bad i)] (w : ℕ)
    (each : ∀ i, (univ.filter (bad i)).card * w ≤ Fintype.card X) :
    (univ.filter fun x => ∃ i, bad i x).card * w ≤ Fintype.card I * Fintype.card X := by
  classical
  have sub : (univ.filter fun x => ∃ i, bad i x) ⊆ univ.biUnion (fun i => univ.filter (bad i)) := by
    intro x hx
    obtain ⟨i, hi⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  calc
    _ ≤ (∑ i, (univ.filter (bad i)).card) * w :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans (card_biUnion_le ..))
    _ ≤ _ := by rw [sum_mul]; simpa using sum_le_sum (s := univ) (fun i _ => each i)

/-- A digest row of the challenge oracle has at most 2^145+1023 preimages of a
specified 272-bit seed except on a 2^-1024 fraction of rows. -/
theorem digestFiberCount {X Y : Type} [Fintype X] [Fintype Y] (r : Y)
    (hX : Fintype.card X = 2^416) (hY : Fintype.card Y = 2^272) :
    (univ.filter fun T : X → Y =>
      2^145 + 1024 ≤ (univ.filter fun h => T h = r).card).card * 2^1024 ≤
      Fintype.card (X → Y) := by
  have h := tableTailPower (fun (_ : X) (v : Y) => v = r)
    (2^145 + 1024) 1024 1 (2^272) 2 (by rw [hX]; positivity)
    (by
      intro i
      have e : univ.filter (fun v : Y => v = r) = {r} := by ext; simp
      rw [e, card_singleton, mul_one, one_mul, hY]) (by rw [hX]; decide +kernel)
  exact h

/-- If every challenge seed has a bounded digest preimage, so does every set of
bad seeds, including a set chosen after seeing the challenge table. -/
theorem pullbackCount {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (S : Finset Y) (m : ℕ)
    (fib : ∀ y, (univ.filter fun x => f x = y).card ≤ m) :
    (univ.filter fun x => f x ∈ S).card ≤ S.card * m := by
  classical
  have sub : (univ.filter fun x => f x ∈ S) ⊆ S.biUnion (fun y => univ.filter fun x => f x = y) := by
    intro x hx
    exact mem_biUnion.mpr ⟨f x, (mem_filter.mp hx).2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  exact ((card_le_card sub).trans (card_biUnion_le ..)).trans
    ((sum_le_sum fun y _ => fib y).trans_eq (by simp))


/-- Count the same event in a product representation of a larger oracle.
The coordinates in R may be exposed to the sender. -/
theorem marginalCount {X Y R : Type} [Fintype X] [Fintype Y] [Fintype R]
    (e : X ≃ Y × R) (p : Y → Prop) [DecidablePred p] (q : X → Prop) [DecidablePred q]
    (eqv : ∀ x, q x ↔ p (e x).1) (d n : ℕ)
    (bound : (univ.filter p).card * d ≤ n * Fintype.card Y) :
    (univ.filter q).card * d ≤ n * Fintype.card X := by
  classical
  have incl : (univ.filter q).map e.toEmbedding ⊆ (univ.filter p) ×ˢ (univ : Finset R) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (eqv x).mp (mem_filter.mp hx).2⟩, mem_univ _⟩
  have card := card_le_card incl
  rw [card_map, card_product, card_univ] at card
  calc
    _ ≤ (univ.filter p).card * Fintype.card R * d := Nat.mul_le_mul_right _ card
    _ = (univ.filter p).card * d * Fintype.card R := by ring
    _ ≤ _ := by rw [Fintype.card_congr e, Fintype.card_prod, ← mul_assoc]; exact Nat.mul_le_mul_right _ bound

abbrev Tags := Fin 3200 → ZMod 2 → Label → ZMod 2
abbrev SeedData := (LinearMap.ker pi0) × (Fin 3200 → Field64.F64) × (Label → Tags)
abbrev SeedTable := Label → SeedData

noncomputable local instance tagsFintype : Fintype Tags := inferInstance
noncomputable local instance saltTagsFintype : Fintype (Label → Tags) := inferInstance
noncomputable local instance dataFintype : Fintype SeedData := inferInstance


/-- Fix a salt, preserving both the common tweak and the common check words. The complement
of the selected tag slice contains all tags at the other salts. -/
@[expose] noncomputable def splitSalt (η : Label) :
    SeedData ≃ Slice × ({s : Label // s ≠ η} → Tags) :=
  ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.funSplitAt η Tags))).trans
    { toFun := fun x => ((x.1, x.2.1, x.2.2.1), x.2.2.2)
      invFun := fun y => (y.1.1, y.1.2.1, y.1.2.2, y.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
abbrev ParamsForCheck := Label × LabelPairs

@[expose] def badAt (v : ParamsForCheck) (data : SeedData) : Prop :=
  structurallyBad v.2.1 v.2.2 ((splitSalt v.1 data).1)

@[expose] noncomputable def badSeeds (v : ParamsForCheck) (T : SeedTable) : Finset Label :=
  univ.filter fun r => badAt v (T r)

set_option exponentiation.threshold 92500 in
/-- The uniform bound is simultaneous over all salts and all effective branch labels,
despite the common check words and tweak across salts. -/
theorem manyBadSeeds :
    (univ.filter fun T : SeedTable => ∃ v, 29348 ≤ (badSeeds v T).card).card * 2^292 ≤
      Fintype.card SeedTable := by
  classical
  have hr (v : ParamsForCheck) : 2^272 * (univ.filter (badAt v)).card ≤
      339 * Fintype.card SeedData := by
    have h := sliceRate v.2.1 v.2.2
    rw [mul_comm (2^272)] at h ⊢
    have k := marginalCount (splitSalt v.1) (structurallyBad v.2.1 v.2.2) (badAt v)
      (fun _ => Iff.rfl) (2^272) 339 (by simpa only [predCount, ← Nat.card_eq_fintype_card] using h)
    simpa only [predCount, ← Nat.card_eq_fintype_card] using k
  have he (v : ParamsForCheck) :
      (univ.filter fun T : SeedTable => 29348 ≤ (badSeeds v T).card).card * 2^92500 ≤
        Fintype.card SeedTable := by
    have h := seedCount (I := Label) (O := SeedData) (badAt v) Profile.card_label (hr v)
    simpa only [badSeeds, SeedTable, predCount, ← Nat.card_eq_fintype_card] using h
  have hu := unionCount (fun v (T : SeedTable) => 29348 ≤ (badSeeds v T).card) (2^92500) he
  have size : Fintype.card ParamsForCheck = 2^92208 := by
    simp only [ParamsForCheck, LabelPairs, Fintype.card_prod, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, ← pow_mul, ← pow_add]
  rw [size, show (2:ℕ)^92500 = 2^292 * 2^92208 from pow_add 2 292 92208,
    ← mul_assoc, mul_comm (2^92208) (Fintype.card SeedTable)] at hu
  have fin := Nat.le_of_mul_le_mul_right hu (Nat.pow_pos (by decide : 0 < 2))
  simpa only [predCount, ← Nat.card_eq_fintype_card] using fin


abbrev Digest := BitVec 416

set_option exponentiation.threshold 1024 in
/-- This table is good simultaneously for all first-message digests, so selecting the
first digest using side information cannot introduce another grinding factor. -/
theorem manyDigestPreimages {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (hX : Fintype.card X = 2^416) (hY : Fintype.card Y = 2^272) :
    (univ.filter fun F : X → X → Y => ∃ dr : X × Y,
      2^145 + 1024 ≤ (univ.filter fun h => F dr.1 h = dr.2).card).card * 2^336 ≤
      Fintype.card (X → X → Y) := by
  classical
  let bad (dr : X × Y) (F : X → X → Y) :=
    2^145 + 1024 ≤ (univ.filter fun h => F dr.1 h = dr.2).card
  have one (dr : X × Y) : (univ.filter (bad dr)).card * 2^1024 ≤ Fintype.card (X → X → Y) := by
    let row (f : X → Y) := 2^145 + 1024 ≤ (univ.filter fun h => f h = dr.2).card
    have h := digestFiberCount (X := X) dr.2 hX hY
    have j := marginalCount (Equiv.funSplitAt dr.1 (X → Y)) row (bad dr)
      (fun _ => Iff.rfl) (2^1024) 1 (by simpa only [row, one_mul, predCount, ← Nat.card_eq_fintype_card] using h)
    simpa only [one_mul] using j
  have hu := unionCount bad (2^1024) one
  have size : Fintype.card (X × Y) = 2^688 := by
    rw [Fintype.card_prod, hX, hY, ← pow_add]
  rw [size, show (2:ℕ)^1024 = 2^336 * 2^688 from pow_add 2 336 688,
    ← mul_assoc, mul_comm (2^688) (Fintype.card (X → X → Y))] at hu
  have fin := Nat.le_of_mul_le_mul_right hu (Nat.pow_pos (by decide : 0 < 2))
  simpa only [bad, predCount, ← Nat.card_eq_fintype_card] using fin


open Cslib.Quantum


/-- Convert an integer count into a uniform probability bound. -/
theorem countedProbability {X : Type} [Fintype X] [Nonempty X]
    (p : X → Prop) [DecidablePred p] {w : ℕ} (hw : 0 < w)
    (h : (univ.filter p).card * w ≤ Fintype.card X) :
    (𝔼 x : X, if p x then (1 : ℝ) else 0) ≤ 1 / w := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole, div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos)
    (by exact_mod_cast hw), one_mul]
  exact_mod_cast h

private theorem averageExceptions {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → ℝ) (a : X → ℝ) (e : Y → ℝ) (d u v : ℝ)
    (h : ∀ x y, f x y ≤ d + e y + a x) (ha : (𝔼 x, a x) ≤ u) (he : (𝔼 y, e y) ≤ v) :
    (𝔼 x, 𝔼 y, f x y) ≤ d + v + u := by
  calc
    _ ≤ 𝔼 x : X, 𝔼 y : Y, (d + e y + a x) :=
      expect_le_expect fun x _ => expect_le_expect fun y _ => h x y
    _ = d + (𝔼 y, e y) + (𝔼 x, a x) := by
      simp_rw [expect_add_distrib, Fintype.expect_const]
    _ ≤ _ := add_le_add (add_le_add le_rfl he) ha
noncomputable local instance tableNonempty : Nonempty SeedTable := by
  classical
  exact ⟨fun _ => (0, fun _ => 0, fun _ _ _ _ => 0)⟩

set_option maxRecDepth 12000 in
set_option exponentiation.threshold 1024 in
/-- Average a sparse-selector bound over the independent main and challenge tables.
The selector may depend on both exposed tables. Its local search guarantee is
quantified over every row predicate. -/
theorem averageStructural {I X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    (hX : Fintype.card X = 2^416)
    (test : SeedTable → (X → X → Label) → (I → X → Bool) → ℝ)
    (shape : SeedTable → (X → X → Label) → I → ParamsForCheck)
    (first : SeedTable → (X → X → Label) → I → X)
    (loss : ℝ) (loss0 : 0 ≤ loss)
    (bounded : ∀ T F m, test T F m ≤ 1)
    (sparse : ∀ T F m (δ : ℝ), 0 ≤ δ →
      (∀ i, (𝔼 v : X, if m i v then (1:ℝ) else 0) ≤ δ) → test T F m ≤ δ*loss) :
    (𝔼 T : SeedTable, 𝔼 F : X → X → Label, test T F (fun i v =>
      decide (F (first T F i) v ∈ badSeeds (shape T F i) T))) ≤
      (29348 * (2^145 + 1024) / 2^416 : ℝ) * loss + 1/2^336 + 1/2^292 := by
  classical
  let A (T : SeedTable) := ∃ v, 29348 ≤ (badSeeds v T).card
  let E (F : X → X → Label) := ∃ dr : X × Label,
    2^145 + 1024 ≤ (univ.filter fun h => F dr.1 h = dr.2).card
  let D : ℝ := 29348 * (2^145 + 1024) / 2^416
  let marked (T : SeedTable) (F : X → X → Label) (i : I) (v : X) : Bool := decide (F (first T F i) v ∈ badSeeds (shape T F i) T)
  let score (T : SeedTable) (F : X → X → Label) := test T F (marked T F)
  have ha : (𝔼 T : SeedTable, if A T then (1 : ℝ) else 0) ≤ 1/2^292 := by
    have h := countedProbability A (w := 2^292) (by positivity) (by
      simpa only [A, predCount, ← Nat.card_eq_fintype_card] using manyBadSeeds)
    exact_mod_cast h
  have he : (𝔼 F : X → X → Label, if E F then (1 : ℝ) else 0) ≤ 1/2^336 := by
    have h := countedProbability E (w := 2^336) (by positivity) (by
      simpa only [E, predCount, ← Nat.card_eq_fintype_card] using manyDigestPreimages hX Profile.card_label)
    exact_mod_cast h
  have hs (T F) : score T F ≤ 1 := bounded T F _
  have good (T F) (a : ¬ A T) (e : ¬ E F) : score T F ≤ D * loss := by
    have density (i) : (𝔼 v : X, if marked T F i v then (1 : ℝ) else 0) ≤ D := by
      have seedBound := Nat.le_of_lt (Nat.lt_of_not_ge (fun h => a ⟨shape T F i, h⟩))
      have fib (r : Label) : (univ.filter fun v => F (first T F i) v = r).card ≤ 2^145 + 1024 :=
        Nat.le_of_lt (Nat.lt_of_not_ge fun h => e ⟨(first T F i, r), h⟩)
      have j := (pullbackCount _ _ _ fib).trans (Nat.mul_le_mul_right _ seedBound)
      simp only [marked, decide_eq_true_eq, Fintype.expect_eq_sum_div_card, sum_boole, hX, D]
      rw [Nat.cast_pow, Nat.cast_ofNat]
      apply div_le_div_of_nonneg_right _ (by positivity : (0:ℝ) ≤ 2^416)
      exact_mod_cast j
    exact sparse T F _ D (by dsimp [D]; positivity) density
  have hD : 0 ≤ D*loss := by dsimp [D]; positivity
  have total (T F) : score T F ≤ D*loss + (if E F then 1 else 0) + (if A T then 1 else 0) := by
    by_cases a : A T <;> by_cases e : E F <;> simp only [a,e,↓reduceIte] <;> first
      | linarith [hs T F] | linarith [good T F a e]
  calc
    _ = 𝔼 T, 𝔼 F, score T F := rfl
    _ ≤ _ := averageExceptions score (fun T => if A T then 1 else 0)
      (fun F => if E F then 1 else 0) (D*loss) _ _ total ha he

set_option maxRecDepth 12000 in
set_option exponentiation.threshold 1024 in
/-- The structural bad-event probability for adaptive selection of a body. The sender may
see every table except the independent binding table in advance, and may query the binding
table in superposition. The readout selects an address from its measured history. Both MLWE
profiles have these seed, digest, label and check dimensions.

The prefix and its initial state can depend on the exposed tables. For each body its effective
labels, salt and first digest may also depend on them. The selection experiment ends at the
body, before receiving the receiver's correction. -/
theorem adaptiveStructural {I X V W B : Type} [Fintype I] [DecidableEq I] [Fintype X]
    [DecidableEq X] [Nonempty X] [Fintype V] [Fintype W] [Fintype B]
    (hX : Fintype.card X = 2^416)
    (step : X → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (p : SeedTable → (X → X → Label) → MeasuredPrefix I X V W B)
    (ψ : SeedTable → (X → X → Label) → ValueState I V W)
    (unit : ∀ T F, ‖ψ T F‖ = 1)
    (read : SeedTable → (X → X → Label) → B → I)
    (shape : SeedTable → (X → X → Label) → I → ParamsForCheck)
    (first : SeedTable → (X → X → Label) → I → X)
    {K : ℝ} (_hK : 0 ≤ K) (cost : ∀ T F, (p T F).updateCost ≤ K) :
    (𝔼 T : SeedTable, 𝔼 F : X → X → Label, 𝔼 H : I → X, ∑ b,
      let i := read T F b
      if F (first T F i) (H i) ∈ badSeeds (shape T F i) T then
        ‖(p T F).state step (ψ T F) H b‖^2 else 0) ≤
      (29348 * (2^145 + 1024) / 2^416 : ℝ) * (K+1)^2 + 1/2^336 + 1/2^292 := by
  classical
  let test (T : SeedTable) (F : X → X → Label) (m : I → X → Bool) : ℝ :=
    𝔼 H : I → X, ∑ b, if m (read T F b) (H (read T F b)) then
      ‖(p T F).state step (ψ T F) H b‖^2 else 0
  have bounded (T F m) : test T F m ≤ 1 := by
    unfold test
    refine (expect_le_expect fun H _ => sum_le_sum (g := fun b => ‖(p T F).state step (ψ T F) H b‖^2)
      (fun b _ => ?_)).trans ?_
    · split_ifs <;> first | rfl | positivity
    · simp only [MeasuredPrefix.sum_sq_state, unit, one_pow, Fintype.expect_const]; rfl
  have sparse (T F m δ) (hδ : 0 ≤ δ)
      (den : ∀ i, (𝔼 v : X, if m i v then (1:ℝ) else 0) ≤ δ) :
      test T F m ≤ δ*(K+1)^2 := by
    have j := AdaptiveFS.sparse_search step (p T F) (ψ T F) (unit T F) (read T F) m hδ den
    exact j.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by linarith [(p T F).updateCost_nonneg]) (by linarith [cost T F]) 2) hδ)
  simpa only [test, decide_eq_true_eq] using
    averageStructural hX test shape first ((K+1)^2) (by positivity) bounded sparse
set_option exponentiation.threshold 1024 in
/-- Arithmetic for a prefix of 2^80 coherent binding queries with no binding-table
services. This excludes key switching and output-rank failure. -/
theorem structuralAt80 :
    (29348 * (2^145 + 1024) / 2^416 : ℝ) * (2 * 2^80 + 1)^2 +
      1/2^336 + 1/2^292 < 1/2^94 := by norm_num
end QromOT.BatchOT.FS
