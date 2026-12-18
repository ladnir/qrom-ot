module

public import QromOT.Algebra.PassingSet

/-!
# Passing labels for grouped OT

Each input can select an arbitrary vector of effective labels. In particular
the two bits encoded by one four-way ciphertext need not act independently.
The check for a pair of inputs is exactly the binary check on the line
joining their two label vectors.
-/

@[expose] public section

namespace QromOT.BatchOT.Grouped

variable {L : Type*} [AddCommGroup L] [Module (ZMod 2) L]
variable (π : L →ₗ[ZMod 2] ZMod 2) {ι B J : Type*}

/-- Test both ends of the line with base point x and direction x + y. -/
def Conflict (x y : ι → L) : Prop :=
  NeedsSeparation π (x + y) 0 (fun _ => 1)

/-- Relative public slots measured from the anchor x. -/
def slots (x y : ι → L) : ι → ZMod 2 := fun i => π (x i + y i)

/-- Coordinates of x and y differ by either zero or the same label δ. -/
def Aligned (δ : L) (x y : ι → L) : Prop :=
  ∀ i, x i + y i = 0 ∨ x i + y i = δ

variable {π} {δ : L} {x y z : ι → L}

theorem cancel (a b c : L) : a + b + (b + c) = a + c := by
  rw [← add_assoc, add_assoc a b b, add_self_eq_zero_of_zmod2, add_zero]

omit [Module (ZMod 2) L] in
theorem Aligned.symm (h : Aligned δ x y) : Aligned δ y x := by
  intro i
  rw [add_comm]
  exact h i

theorem Aligned.trans (h : Aligned δ x y) (h' : Aligned δ y z) : Aligned δ x z := by
  intro i
  rw [← cancel (x i) (y i) (z i)]
  rcases h i with e | e <;> rcases h' i with f | f <;>
    simp [e, f, add_self_eq_zero_of_zmod2]

theorem Aligned.labels (hd : π δ = 1) (h : Aligned δ x y) :
    y = eff x (fun _ => δ) (slots π x y) := by
  funext i
  have hx : x i + y i = π (x i + y i) • δ := by
    rcases h i with e | e <;> simp [e, hd]
  change y i = x i + π (x i + y i) • δ
  rw [← hx, ← add_assoc, add_self_eq_zero_of_zmod2, zero_add]

theorem single_direction (h : ¬ Conflict π x y) {i : ι} (hi : x i ≠ y i) :
    π (x i + y i) = 1 ∧ Aligned (x i + y i) x y := by
  have hne : x i + y i ≠ 0 := fun e => hi (eq_of_add_eq_zero_of_zmod2 e)
  have flip : ∀ j : ι, (0 : ι → ZMod 2) j ≠ (fun _ => (1 : ZMod 2)) j :=
    fun _ => zero_ne_one
  refine ⟨zmod2_eq_one_of_ne_zero fun e =>
    h (needsSeparation_of_even π (x + y) (flip i) hne e), ?_⟩
  intro j
  exact or_iff_not_imp_left.mpr fun hj => by_contra fun hji =>
    h (needsSeparation_of_two_classes π (x + y) (flip j) (flip i) hj hne hji)

/-- A pair fixes the direction for every third compatible point. -/
theorem common_direction (hxy : ¬ Conflict π x y) (hxz : ¬ Conflict π x z)
    (hyz : ¬ Conflict π y z) {i : ι} (hi : x i ≠ y i) :
    Aligned (x i + y i) x z := by
  obtain ⟨hπ, h⟩ := single_direction hxy hi
  by_cases e : x i = z i
  · have h' := (single_direction hyz (i := i) (by rw [← e]; exact Ne.symm hi)).2
    rw [← e, add_comm (y i)] at h'
    exact h.trans h'
  obtain ⟨hπ', h'⟩ := single_direction hxz e
  have heq : y i = z i := by
    by_contra hn
    have hy := (single_direction hyz hn).1
    rw [← cancel (y i) (x i) (z i), add_comm (y i), map_add, hπ, hπ',
      zmod2_add_self] at hy
    exact zero_ne_one hy
  rw [heq]
  exact h'

/-- With any fixed anchor, relative slots distinguish compatible labels. -/
theorem eq_of_slots (h : ¬ Conflict π y z) (he : slots π x y = slots π x z) :
    y = z := by
  by_contra hn
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have hπ := (single_direction h hi).1
  have e := congrFun he i
  unfold slots at e
  rw [← cancel (y i) (x i) (z i), add_comm (y i), map_add, e,
    zmod2_add_self] at hπ
  exact zero_ne_one hπ

variable [Fintype ι] (π) (a : J → ι → ZMod 2)
  (g : J → ZMod 2 → L → ZMod 2) (T : J → ZMod 2 → ZMod 2)

/-- The receiver's checks on a decoded vector. -/
def Accept (v : ι → L) : Prop :=
  ∀ j, T j (π (mix (a j) v)) = g j (π (mix (a j) v)) (mix (a j) v)

/-- The good event depends on the effective labels and challenge, before
the sender chooses its tags. -/
def Separates (c : B → ι → L) : Prop :=
  ∀ b b', Conflict π (c b) (c b') →
    Separated π a g (c b) (c b + c b') 0 (fun _ => 1)

variable {π a g T} {c : B → ι → L} {b b' : B}

theorem compatible (hs : Separates π a g c) (hb : Accept π a g T (c b))
    (hb' : Accept π a g T (c b')) : ¬ Conflict π (c b) (c b') := by
  intro hn
  apply not_both_pass π a g T _ _ (hs b b' hn)
  have e0 : eff (c b) (c b + c b') 0 = c b := by ext; simp [eff]
  have e1 : eff (c b) (c b + c b') (fun _ => 1) = c b' := by
    ext; simp [eff, ← add_assoc, add_self_eq_zero_of_zmod2]
  unfold Passes checkLabel
  rw [e0, e1]
  exact ⟨hb, hb'⟩

/-- Even for a nonlinear table the slot map is one-to-one on passing choices. -/
theorem slots_injective (hs : Separates π a g c) (hc : Function.Injective c)
    (anchor : B) : Set.InjOn (fun b => slots π (c anchor) (c b))
      {b | Accept π a g T (c b)} :=
  fun _ hb _ hb' he => hc (eq_of_slots (compatible hs hb hb') he)

/-- A second passing choice suffices to identify a common direction. -/
theorem direction_of_pass (hs : Separates π a g c) (hc : Function.Injective c)
    (hb : Accept π a g T (c b)) (hb' : Accept π a g T (c b')) (hn : b ≠ b') :
    ∃ i, π (c b i + c b' i) = 1 ∧
      ∀ u, Accept π a g T (c u) → Aligned (c b i + c b' i) (c b) (c u) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hc.ne hn)
  have h := compatible hs hb hb'
  exact ⟨i, (single_direction h hi).1, fun _ hu =>
    common_direction h (compatible hs hb hu) (compatible hs hb' hu) hi⟩

end QromOT.BatchOT.Grouped
