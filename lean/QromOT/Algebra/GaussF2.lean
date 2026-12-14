module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Gaussian elimination over `𝔽₂`

A computable decision procedure for homogeneous linear systems over `𝔽₂`, for use by a
simulator: `findNonzero sys` returns a nonzero solution of `sys` when one exists and `none`
otherwise. Nothing is defined by existence, by `Classical`, or by a search over `Fin n → Bool`.

**Algorithm** (`elim`, structural recursion on the number `n` of unknowns). For unknown `0`,
take the first equation with a `1` in column `0` as the pivot (`pivotSplit`).

* No pivot: unknown `0` occurs in no equation, so `x = (1, 0, …, 0)` is a solution.
* Pivot `p`: XOR `p` into every other equation with a `1` in column `0` (one row operation
  each), drop column `0` (`reduce`), and solve the remaining system on `n` unknowns. From a
  nonzero solution `y` of it, set `x₀ := ⟨tail p, y⟩` so that `p` holds; if it has none, the
  original has none.

The second component of `elim` counts the row XORs performed.

* `findNonzero_sound` **(G1)**, `findNonzero_complete` **(G2)**.
* `findNonzeroOn_sound`, `findNonzeroOn_complete` **(G3)**: the support-restricted form, by
  adding the unit equation `xᵢ = 0` for each excluded coordinate.
* `findNonzeroZ_sound`, `findNonzeroZ_complete`, `findNonzeroZ_isSome_iff` **(G4)**: the same
  statements for `a : Fin m → Fin n → ZMod 2` and `w : Fin n → ZMod 2`.
* `steps_le` **(G5)**: `steps sys ≤ sys.length * n`.
-/

@[expose] public section

namespace QromOT.BatchOT.GaussF2

/-- One equation over `n` unknowns: its coefficient vector. -/
abbrev Eqn (n : ℕ) := Fin n → Bool

/-- A homogeneous system: a list of equations. -/
abbrev System (n : ℕ) := List (Eqn n)

/-- The value of the equation `e` at `x`: the XOR over `i` of `e i && x i`. -/
def eval : {n : ℕ} → Eqn n → (Fin n → Bool) → Bool
  | 0, _, _ => false
  | _ + 1, e, x => xor (e 0 && x 0) (eval (Fin.tail e) (Fin.tail x))

/-- `x` satisfies every equation of `sys`. -/
def Sat {n : ℕ} (sys : System n) (x : Fin n → Bool) : Prop :=
  ∀ e ∈ sys, eval e x = false

/-- Coordinatewise XOR of two equations (one row operation, `n` bit operations). -/
def addEqn {n : ℕ} (e p : Eqn n) : Eqn n := fun i => xor (e i) (p i)

/-- Split off the first equation with a `1` in column `0`, keeping the others in order. -/
def pivotSplit {n : ℕ} : System (n + 1) → Option (Eqn (n + 1) × System (n + 1))
  | [] => none
  | e :: es => if e 0 then some (e, es) else (pivotSplit es).map fun pr => (pr.1, e :: pr.2)

/-- Clear column `0` of the equations `r` with the pivot `p`, then drop column `0`. -/
def reduce {n : ℕ} (p : Eqn (n + 1)) (r : System (n + 1)) : System n :=
  r.map fun e => Fin.tail (if e 0 then addEqn e p else e)

/-- The elimination: a nonzero solution if there is one, and the number of row XORs. -/
def elim : {n : ℕ} → System n → Option (Fin n → Bool) × ℕ
  | 0, _ => (none, 0)
  | _ + 1, sys =>
    match pivotSplit sys with
    | none => (some (Fin.cons true fun _ => false), 0)
    | some (p, r) =>
      let res := elim (reduce p r)
      (res.1.map fun y => Fin.cons (eval (Fin.tail p) y) y, r.countP (fun e => e 0) + res.2)

/-- A nonzero solution of `sys`, or `none` if `sys` has only the zero solution. -/
def findNonzero {n : ℕ} (sys : System n) : Option (Fin n → Bool) := (elim sys).1

/-- The number of row operations (XOR of one equation into another, `n` bit operations each)
performed by `findNonzero sys`. -/
def steps {n : ℕ} (sys : System n) : ℕ := (elim sys).2

/-! ### Evaluation lemmas -/

theorem eval_succ {n : ℕ} (e : Eqn (n + 1)) (x : Fin (n + 1) → Bool) :
    eval e x = xor (e 0 && x 0) (eval (Fin.tail e) (Fin.tail x)) := rfl

theorem eval_addEqn {n : ℕ} (e p : Eqn n) (x : Fin n → Bool) :
    eval (addEqn e p) x = xor (eval e x) (eval p x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [eval_succ, eval_succ e, eval_succ p]
    have : Fin.tail (addEqn e p) = addEqn (Fin.tail e) (Fin.tail p) := rfl
    rw [this, ih]
    simp only [addEqn]
    generalize e 0 = a; generalize p 0 = b; generalize x 0 = c
    generalize eval (Fin.tail e) (Fin.tail x) = u; generalize eval (Fin.tail p) (Fin.tail x) = v
    revert a b c u v; decide

theorem tail_false {n : ℕ} : Fin.tail (fun _ => false : Fin (n + 1) → Bool) = fun _ => false :=
  rfl

theorem eval_zero_right {n : ℕ} (e : Eqn n) : eval e (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eval_succ, tail_false, ih]; simp

theorem eval_zero_left {n : ℕ} (x : Fin n → Bool) : eval (fun _ => false) x = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eval_succ, tail_false, ih]; simp

theorem eq_zero_of_tail {n : ℕ} {x : Fin (n + 1) → Bool} (h0 : x 0 = false)
    (ht : Fin.tail x = fun _ => false) : x = fun _ => false := by
  funext i
  refine Fin.cases h0 (fun j => ?_) i
  exact congrFun ht j

/-- The reduced form of `e` evaluates at `tail x` to `eval e x`, or to `eval e x ⊕ eval p x`
when `p` was added. -/
theorem eval_reduced {n : ℕ} (p e : Eqn (n + 1)) (hp : p 0 = true) (x : Fin (n + 1) → Bool) :
    eval (Fin.tail (if e 0 then addEqn e p else e)) (Fin.tail x) =
      if e 0 then xor (eval e x) (eval p x) else eval e x := by
  by_cases he : e 0 = true
  · simp only [he, ite_true]
    rw [← eval_addEqn, eval_succ (addEqn e p)]
    simp [addEqn, he, hp]
  · have he' : e 0 = false := by simpa using he
    simp only [he', Bool.false_eq_true, ite_false]
    rw [eval_succ e]
    simp [he']

/-! ### The pivot split -/

theorem pivotSplit_none {n : ℕ} {sys : System (n + 1)} (h : pivotSplit sys = none) :
    ∀ e ∈ sys, e 0 = false := by
  induction sys with
  | nil => simp
  | cons e es ih =>
    by_cases he : e 0 = true
    · simp [pivotSplit, he] at h
    · have he' : e 0 = false := by simpa using he
      simp only [pivotSplit, he', Bool.false_eq_true, ite_false, Option.map_eq_none_iff] at h
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact he'
      · exact ih h f hf

theorem pivotSplit_some {n : ℕ} {sys : System (n + 1)} {p : Eqn (n + 1)} {r : System (n + 1)}
    (h : pivotSplit sys = some (p, r)) :
    p 0 = true ∧ p ∈ sys ∧ (∀ e ∈ r, e ∈ sys) ∧ (∀ e ∈ sys, e = p ∨ e ∈ r) ∧
      sys.length = r.length + 1 := by
  induction sys generalizing r with
  | nil => simp [pivotSplit] at h
  | cons e es ih =>
    by_cases he : e 0 = true
    · simp only [pivotSplit, he, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨he, List.mem_cons_self, fun f hf => List.mem_cons_of_mem _ hf, ?_, rfl⟩
      intro f hf
      rcases List.mem_cons.1 hf with rfl | hf
      · exact Or.inl rfl
      · exact Or.inr hf
    · have he' : e 0 = false := by simpa using he
      simp only [pivotSplit, he', Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨⟨p', r'⟩, hpr, hpr'⟩ := h
      simp only [Prod.mk.injEq] at hpr'
      obtain ⟨rfl, rfl⟩ := hpr'
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih hpr
      refine ⟨h1, List.mem_cons_of_mem _ h2, ?_, ?_, by simp [h5]⟩
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h3 f hf)
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact Or.inr List.mem_cons_self
        · rcases h4 f hf with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)

/-! ### Correctness -/

/-- **(G1)** A returned vector is a nonzero solution. -/
theorem findNonzero_sound {n : ℕ} {sys : System n} {x : Fin n → Bool}
    (h : findNonzero sys = some x) : Sat sys x ∧ x ≠ fun _ => false := by
  induction n with
  | zero => simp [findNonzero, elim] at h
  | succ n ih =>
    unfold findNonzero elim at h
    split at h
    · rename_i hnone
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨fun e he => ?_, fun h0 => by simpa using congrFun h0 0⟩
      rw [eval_succ, pivotSplit_none hnone e he]
      simpa [Fin.tail] using eval_zero_right (Fin.tail e)
    · rename_i p r hpr
      obtain ⟨hp0, -, -, hmem, -⟩ := pivotSplit_some hpr
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨y, hy, rfl⟩ := h
      obtain ⟨hsat, hne⟩ := ih (sys := reduce p r) hy
      have hp : eval p (Fin.cons (eval (Fin.tail p) y) y) = false := by
        rw [eval_succ]; simp [hp0]
      refine ⟨fun e he => ?_, fun h0 => hne ?_⟩
      · rcases hmem e he with rfl | her
        · exact hp
        · have := hsat _ (List.mem_map_of_mem (f := fun e => Fin.tail
            (if e 0 then addEqn e p else e)) her)
          have hxt : Fin.tail (Fin.cons (eval (Fin.tail p) y) y : Fin (n + 1) → Bool) = y :=
            Fin.tail_cons (α := fun _ => Bool) _ _
          have key := eval_reduced p e hp0 (Fin.cons (eval (Fin.tail p) y) y)
          rw [hxt, hp] at key
          rw [key] at this
          split at this <;> simpa using this
      · have := congrArg Fin.tail h0
        rw [tail_false] at this
        simpa [Fin.tail_cons] using this

/-- **(G2)** If `findNonzero` returns `none`, the only solution is zero. -/
theorem findNonzero_complete {n : ℕ} {sys : System n} (h : findNonzero sys = none) :
    ∀ x, Sat sys x → x = fun _ => false := by
  induction n with
  | zero => intro x _; funext i; exact i.elim0
  | succ n ih =>
    unfold findNonzero elim at h
    split at h
    · simp at h
    · rename_i p r hpr
      obtain ⟨hp0, hpmem, hrsub, -, -⟩ := pivotSplit_some hpr
      simp only [Option.map_eq_none_iff] at h
      intro x hx
      have hpx := hx p hpmem
      have htail : Sat (reduce p r) (Fin.tail x) := by
        intro e' he'
        obtain ⟨e, her, rfl⟩ := List.mem_map.1 he'
        rw [eval_reduced p e hp0, hx e (hrsub e her), hpx]
        split <;> rfl
      have ht := ih h _ htail
      refine eq_zero_of_tail ?_ ht
      rw [eval_succ, ht, eval_zero_right, hp0] at hpx
      simpa using hpx

/-! ### Support restriction (G3) -/

/-- The equation `xᵢ = 0`. -/
def unitEqn {n : ℕ} (i : Fin n) : Eqn n := fun k => decide (k = i)

theorem eval_unitEqn {n : ℕ} (i : Fin n) (x : Fin n → Bool) : eval (unitEqn i) x = x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [eval_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · have : Fin.tail (unitEqn (0 : Fin (n + 1))) = fun _ => false := by
        funext k; simp [Fin.tail, unitEqn, Fin.succ_ne_zero]
      rw [this, eval_zero_left]; simp [unitEqn]
    · have : Fin.tail (unitEqn j.succ) = unitEqn j := by
        funext k; simp [Fin.tail, unitEqn]
      rw [this, ih]; simp [unitEqn, Fin.tail, (Fin.succ_ne_zero j).symm]

/-- One equation `xᵢ = 0` for each coordinate outside the support. -/
def exclusions {n : ℕ} (supp : Fin n → Bool) : System n :=
  ((List.finRange n).filter fun i => !supp i).map unitEqn

theorem sat_exclusions_iff {n : ℕ} (supp : Fin n → Bool) (x : Fin n → Bool) :
    Sat (exclusions supp) x ↔ ∀ i, supp i = false → x i = false := by
  simp [Sat, exclusions, eval_unitEqn]

/-- A nonzero solution of `sys` supported on `supp`, or `none` if there is none. -/
def findNonzeroOn {n : ℕ} (supp : Fin n → Bool) (sys : System n) : Option (Fin n → Bool) :=
  findNonzero (sys ++ exclusions supp)

theorem sat_append {n : ℕ} (s t : System n) (x : Fin n → Bool) :
    Sat (s ++ t) x ↔ Sat s x ∧ Sat t x := by
  simp only [Sat, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

/-- **(G3)** A returned vector is a nonzero solution vanishing outside `supp`. -/
theorem findNonzeroOn_sound {n : ℕ} {supp : Fin n → Bool} {sys : System n} {x : Fin n → Bool}
    (h : findNonzeroOn supp sys = some x) :
    Sat sys x ∧ x ≠ (fun _ => false) ∧ ∀ i, supp i = false → x i = false := by
  obtain ⟨hs, hne⟩ := findNonzero_sound h
  rw [sat_append, sat_exclusions_iff] at hs
  exact ⟨hs.1, hne, hs.2⟩

/-- **(G3)** If `findNonzeroOn` returns `none`, the only solution vanishing outside `supp` is
zero. -/
theorem findNonzeroOn_complete {n : ℕ} {supp : Fin n → Bool} {sys : System n}
    (h : findNonzeroOn supp sys = none) :
    ∀ x, Sat sys x → (∀ i, supp i = false → x i = false) → x = fun _ => false := by
  intro x hs hsupp
  exact findNonzero_complete h x ((sat_append _ _ _).2 ⟨hs, (sat_exclusions_iff _ _).2 hsupp⟩)

/-! ### Operation count (G5) -/

/-- **(G5)** The elimination performs at most `sys.length * n` row XORs (each of at most `n`
bit operations). -/
theorem steps_le {n : ℕ} (sys : System n) : steps sys ≤ sys.length * n := by
  induction n with
  | zero => simp [steps, elim]
  | succ n ih =>
    unfold steps elim
    split
    · exact Nat.zero_le _
    · rename_i p r hpr
      obtain ⟨-, -, -, -, hlen⟩ := pivotSplit_some hpr
      have h1 : (elim (reduce p r)).2 ≤ r.length * n := by
        simpa [steps, reduce] using ih (reduce p r)
      have h2 : r.countP (fun e => e 0) ≤ r.length := List.countP_le_length
      show List.countP (fun e => e 0) r + (elim (reduce p r)).2 ≤ _
      rw [hlen, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

/-! ### Bridge to `ZMod 2` (G4) -/

/-- `Bool` as `ZMod 2`. -/
def toZ (b : Bool) : ZMod 2 := if b then 1 else 0

/-- `ZMod 2` as `Bool`. -/
def ofZ (z : ZMod 2) : Bool := decide (z = 1)

theorem toZ_ofZ (z : ZMod 2) : toZ (ofZ z) = z := by
  fin_cases z <;> rfl

theorem toZ_xor (a b : Bool) : toZ (xor a b) = toZ a + toZ b := by
  cases a <;> cases b <;> rfl

theorem toZ_and (a b : Bool) : toZ (a && b) = toZ a * toZ b := by
  cases a <;> cases b <;> rfl

theorem toZ_eq_zero (b : Bool) : toZ b = 0 ↔ b = false := by
  cases b <;> decide

theorem toZ_eval {n : ℕ} (e : Eqn n) (x : Fin n → Bool) :
    toZ (eval e x) = ∑ i, toZ (e i) * toZ (x i) := by
  induction n with
  | zero => simp [eval, toZ]
  | succ n ih =>
    rw [eval_succ, toZ_xor, toZ_and, ih, Fin.sum_univ_succ]
    rfl

/-- The system of `a : Fin m → Fin n → ZMod 2`, one equation per row. -/
def systemOf {m n : ℕ} (a : Fin m → Fin n → ZMod 2) : System n :=
  List.ofFn fun j i => ofZ (a j i)

/-- `findNonzero` on the system of `a`, read back in `ZMod 2`. -/
def findNonzeroZ {m n : ℕ} (a : Fin m → Fin n → ZMod 2) : Option (Fin n → ZMod 2) :=
  (findNonzero (systemOf a)).map fun x i => toZ (x i)

theorem sat_systemOf_iff {m n : ℕ} (a : Fin m → Fin n → ZMod 2) (x : Fin n → Bool) :
    Sat (systemOf a) x ↔ ∀ j, ∑ i, a j i * toZ (x i) = 0 := by
  simp only [Sat, systemOf, List.forall_mem_ofFn_iff, ← toZ_eq_zero, toZ_eval, toZ_ofZ]

/-- **(G4)** A returned `w` is a nonzero solution of `∑ i, a j i * w i = 0` for all `j`. -/
theorem findNonzeroZ_sound {m n : ℕ} {a : Fin m → Fin n → ZMod 2} {w : Fin n → ZMod 2}
    (h : findNonzeroZ a = some w) : (∀ j, ∑ i, a j i * w i = 0) ∧ w ≠ 0 := by
  simp only [findNonzeroZ, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨hs, hne⟩ := findNonzero_sound hx
  refine ⟨(sat_systemOf_iff a x).1 hs, fun h0 => hne ?_⟩
  funext i
  exact (toZ_eq_zero _).1 (congrFun h0 i)

/-- **(G4)** If `findNonzeroZ` returns `none`, the only solution is zero. -/
theorem findNonzeroZ_complete {m n : ℕ} {a : Fin m → Fin n → ZMod 2}
    (h : findNonzeroZ a = none) : ∀ w : Fin n → ZMod 2, (∀ j, ∑ i, a j i * w i = 0) → w = 0 := by
  simp only [findNonzeroZ, Option.map_eq_none_iff] at h
  intro w hw
  have hx : Sat (systemOf a) fun i => ofZ (w i) :=
    (sat_systemOf_iff a _).2 (by simpa only [toZ_ofZ] using hw)
  have h0 := findNonzero_complete h _ hx
  funext i
  rw [← toZ_ofZ (w i)]
  simpa [toZ] using congrArg toZ (congrFun h0 i)

/-- **(G4)** `findNonzeroZ a` succeeds exactly when a nonzero solution exists. -/
theorem findNonzeroZ_isSome_iff {m n : ℕ} (a : Fin m → Fin n → ZMod 2) :
    (findNonzeroZ a).isSome ↔ ∃ w : Fin n → ZMod 2, w ≠ 0 ∧ ∀ j, ∑ i, a j i * w i = 0 := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
    exact ⟨w, (findNonzeroZ_sound hw).2, (findNonzeroZ_sound hw).1⟩
  · rintro ⟨w, hne, hw⟩
    cases hz : findNonzeroZ a with
    | some _ => rfl
    | none => exact absurd (findNonzeroZ_complete hz w hw) hne

/-! ### Examples -/

/-- A 3 × 4 system whose solutions are `0` and `1111`. -/
def exampleSys : System 4 :=
  [![true, true, false, false], ![true, false, true, false], ![true, false, false, true]]

example : (findNonzero exampleSys).map List.ofFn = some [true, true, true, true] := by decide

example : steps exampleSys = 3 := by decide

/-- Excluding coordinate `3` leaves only the zero solution. -/
example : findNonzeroOn ![true, true, true, false] exampleSys = none := by decide

end QromOT.BatchOT.GaussF2
