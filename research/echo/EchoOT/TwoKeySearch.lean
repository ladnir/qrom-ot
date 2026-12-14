module

public import EchoOT.KeyDensity
public import EchoOT.TableRefresh
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all EchoOT.Hybrid

/-!
# Two-address search in a measured oracle prefix

Changing one table entry gives a signed sum over a terminal choice and two
choices per query. At a query choice, the signed terms retain only the row of
the programmed address. Applying the expansion at two distinct addresses
retains the same linear branches and the full classical history of the prefix.

The expansion follows the single- and multi-point telescoping argument of
Don, Fehr and Majenz, *The Measure-and-Reprogram Technique 2.0*, Lemmas 1 and 4.
-/

public section

namespace EchoOT.TwoKeySearch

open Finset MeasuredQueries
open scoped BigOperators

section Expansion

variable {X W : Type} {w : Nat} [Fintype X] [Fintype W]

abbrev Space (X : Type) (w : Nat) (W : Type) [Fintype X] [Fintype W] := Hybrid.Registers X w W
abbrev Gate (X : Type) (w : Nat) (W : Type) [Fintype X] [Fintype W] := Space X w W →ₗ[ℂ] Space X w W

/-- The same local preparations and measurements, with a possibly different
linear query operation in each slot. A projection leaves an unnormalized
state, so following operations can continue without dividing by its weight. -/
@[expose] noncomputable def mixedBranch (op : Nat → Gate X w W)
    (ψ : Space X w W) {T : Type} [Fintype T] :
    Schedule X w W T → T → Space X w W
  | .start, () => ψ
  | .localStep (history := _) (outcomes := _) p emit, (t, o) =>
    ClassicalPort.residual o (emit t (mixedBranch op ψ p t))
  | .slot (history := _) (outcomes := _) p prepare emit, (t, o) =>
    ClassicalPort.residual o (emit t (op (queries p) (prepare t (mixedBranch op ψ p t))))

theorem mixedBranch_const {T : Type} [Fintype T] (p : Schedule X w W T)
    (H : X → BitVec w) (ψ : Space X w W) (t : T) :
    mixedBranch (fun _ => (Hybrid.queryGate H).toLinearEquiv.toLinearMap) ψ p t = branch H ψ p t := by
  induction p with
  | start => cases t; rfl
  | localStep p emit ih => obtain ⟨t,o⟩ := t; simp only [mixedBranch, branch, ih t]
  | slot p prepare emit ih => obtain ⟨t,o⟩ := t; simp only [mixedBranch, branch, ih t]; rfl

theorem mixedBranch_congr {T : Type} [Fintype T] (p : Schedule X w W T)
    {base top : Nat → Gate X w W}
    (h : ∀ i < queries p, base i = top i) (ψ : Space X w W) (t : T) :
    mixedBranch base ψ p t = mixedBranch top ψ p t := by
  induction p with
  | start => cases t; rfl
  | localStep p emit ih => obtain ⟨t,o⟩ := t; simp only [mixedBranch, ih h t]
  | slot p prepare emit ih =>
    obtain ⟨t,o⟩ := t
    have prior (i : Nat) (hi : i < queries p) : base i = top i := h i (by simp [queries]; omega)
    have last := h (queries p) (by simp [queries])
    simp only [mixedBranch, ih prior t, last]

/-- `after = false` applies the old query at the projected slot.
`after = true` applies the new query there. All later queries use `top`. -/
def switch (base top : Nat → Gate X w W) (project : Gate X w W)
    (cut : Nat) (after : Bool) (i : Nat) : Gate X w W :=
  if i < cut then base i
  else if i = cut then (if after then top i else base i).comp project
  else top i

private theorem switch_late (base top : Nat → Gate X w W) (project : Gate X w W)
    (cut : Nat) (after : Bool) {i : Nat} (h : cut < i) : switch base top project cut after i = top i :=
  by simp [switch, show ¬i < cut by omega, show i ≠ cut by omega]

/-- The exact one-entry amplitude expansion with every measured outcome
retained. The point-local identity is the only condition on the queries. -/
theorem switch_expansion {T : Type} [Fintype T] (p : Schedule X w W T)
    (base top : Nat → Gate X w W) (project : Gate X w W)
    (support : ∀ i < queries p, ∀ u, top i (project u) - base i (project u) = top i u - base i u)
    (ψ : Space X w W) (t : T) :
    mixedBranch top ψ p t = mixedBranch base ψ p t +
      ∑ i ∈ range (queries p), (mixedBranch (switch base top project i true) ψ p t -
        mixedBranch (switch base top project i false) ψ p t) := by
  induction p with
  | start => cases t; simp [mixedBranch, queries]
  | localStep p emit ih =>
    obtain ⟨t,o⟩ := t
    let finish := (ClassicalPort.residual o).comp (emit t).toLinearMap
    have h := congrArg finish (ih support t)
    simpa only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, finish, queries, mixedBranch,
      map_add, map_sum, map_sub] using h
  | slot p prepare emit ih =>
    obtain ⟨t,o⟩ := t
    let j := queries p
    let prep := (prepare t).toLinearMap
    let read := (ClassicalPort.residual o).comp (emit t).toLinearMap
    let finish := read.comp ((top j).comp prep)
    have body := congrArg finish (ih (fun i hi => support i (by simp [queries]; omega)) t)
    simp only [map_add, map_sum, map_sub] at body
    rw [queries, Finset.sum_range_succ]
    change finish (mixedBranch top ψ p t) = _
    rw [body]
    have earlier (i : Nat) (hi : i ∈ range j) (b : Bool) :
        mixedBranch (switch base top project i b) ψ (.slot p prepare emit) (t,o) =
          finish (mixedBranch (switch base top project i b) ψ p t) := by
      have hj : i < queries p := mem_range.mp hi
      simp only [mixedBranch, switch_late base top project i b hj, finish,
        LinearMap.comp_apply, read, prep, j, LinearIsometry.coe_toLinearMap]
    have summed : (∑ i ∈ range j, (mixedBranch (switch base top project i true) ψ (.slot p prepare emit) (t,o) -
        mixedBranch (switch base top project i false) ψ (.slot p prepare emit) (t,o))) =
        ∑ i ∈ range j, (finish (mixedBranch (switch base top project i true) ψ p t) -
          finish (mixedBranch (switch base top project i false) ψ p t)) :=
      sum_congr rfl fun i hi => by rw [earlier i hi true, earlier i hi false]
    rw [summed]
    have atLast (b : Bool) :
        mixedBranch (switch base top project j b) ψ (.slot p prepare emit) (t,o) =
          read ((if b then top j else base j) (project (prep (mixedBranch base ψ p t)))) := by
      have prior := mixedBranch_congr p (base := switch base top project j b) (top := base)
        (fun i hi => by simp [switch, j, hi]) ψ t
      simp only [mixedBranch, prior, switch, j, lt_irrefl, ite_false, ite_true, LinearMap.comp_apply,
        read, prep, LinearIsometry.coe_toLinearMap]
    rw [atLast true, atLast false]
    simp only [ite_true, Bool.false_eq_true, ite_false, ← map_sub]
    rw [support j (by simp [j, queries]), map_sub]
    change finish (mixedBranch base ψ p t) + _ =
      read (base j (prep (mixedBranch base ψ p t))) + (_ +
        (finish (mixedBranch base ψ p t) - read (base j (prep (mixedBranch base ψ p t)))))
    abel

abbrev Choice (q : Nat) := Option (Fin q × Bool)

/-- The terminal choice does not intervene in the query sequence. The
actual output later supplies the address for that choice. -/
def choose {q : Nat} (base top : Nat → Gate X w W) (project : Gate X w W) :
    Choice q → Nat → Gate X w W
  | none => base
  | some (i,b) => switch base top project i b

private def signed {q : Nat} (f : Choice q → Space X w W) : Choice q → Space X w W
  | none => f none
  | some (i,true) => f (some (i,true))
  | some (i,false) => -f (some (i,false))

private theorem signed_norm {q : Nat} (f : Choice q → Space X w W) (c : Choice q) :
    ‖signed f c‖ = ‖f c‖ := by
  cases c with
  | none => rfl
  | some p => obtain ⟨i,b⟩ := p; cases b <;> simp [signed]

private theorem sum_signed {q : Nat} (f : Choice q → Space X w W) :
    (∑ c : Choice q, signed f c) = f none +
      ∑ i : Fin q, (f (some (i,true)) - f (some (i,false))) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, signed, sub_eq_add_neg]

/-- The squared one-entry loss is `2q+1` times the sum of the measured
choice weights. Dividing the sum by its `2q+1` choices gives the quadratic
loss. This statement is pointwise in the final classical history. -/
theorem switch_energy {T : Type} [Fintype T] (p : Schedule X w W T)
    (base top : Nat → Gate X w W) (project : Gate X w W)
    (support : ∀ i < queries p, ∀ u, top i (project u) - base i (project u) = top i u - base i u)
    (ψ : Space X w W) (t : T) :
    ‖mixedBranch top ψ p t‖ ^ 2 ≤ (2 * (queries p : ℝ) + 1) *
      ∑ c : Choice (queries p), ‖mixedBranch (choose base top project c) ψ p t‖ ^ 2 := by
  let f (c : Choice (queries p)) := mixedBranch (choose base top project c) ψ p t
  have amp : mixedBranch top ψ p t = ∑ c, signed f c := by
    rw [sum_signed, switch_expansion p base top project support]
    simp only [f, choose]
    exact congrArg (fun v => mixedBranch base ψ p t + v) (Fin.sum_univ_eq_sum_range _ _).symm
  have card : (Fintype.card (Choice (queries p)) : ℝ) = 2 * (queries p : ℝ) + 1 := by
    simp [Choice, mul_comm, add_comm]
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Choice (queries p)))
    (fun c => ‖f c‖) (fun _ => (1 : ℝ))
  rw [amp]
  calc
    _ ≤ (∑ c, ‖signed f c‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ c, ‖f c‖) ^ 2 := by simp only [signed_norm]
    _ ≤ _ := by
      rw [mul_comm (2 * (queries p : ℝ) + 1)]
      simpa only [mul_one, one_pow, sum_const, nsmul_eq_mul, Finset.card_univ, card] using cauchy

/-- Keep the unnormalized query-register row for address `a`. -/
@[expose] noncomputable def projectAddress [DecidableEq X] (a : X) : Gate X w W where
  toFun ψ := WithLp.toLp 2 fun idx => if idx.1.1 = a then ψ idx else 0
  map_add' ψ φ := by
    ext idx
    by_cases h : idx.1.1 = a <;> simp [h]
  map_smul' c ψ := by
    ext idx
    by_cases h : idx.1.1 = a <;> simp [h]

@[simp] theorem projectAddress_apply [DecidableEq X] (a : X) (ψ : Space X w W)
    (idx : Basis X w W) : projectAddress a ψ idx = if idx.1.1 = a then ψ idx else 0 := rfl

private theorem query_apply (H : X → BitVec w) (ψ : Space X w W) (a : X) (k : BitVec w) (z : W) :
    Hybrid.queryGate H ψ ((a,k),z) = ψ ((a,k ^^^ H a),z) := by
  have h := congrFun (congrFun (congrFun (Hybrid.amplitudes_queryGate H ψ) a) k) z
  simpa only [Hybrid.amplitudes, QueryAmplitude.applyQuery_at] using h

theorem query_delta_project [DecidableEq X] (H G : X → BitVec w) (a : X)
    (same : ∀ x, x ≠ a → G x = H x) (ψ : Space X w W) :
    Hybrid.queryGate G (projectAddress a ψ) - Hybrid.queryGate H (projectAddress a ψ) =
      Hybrid.queryGate G ψ - Hybrid.queryGate H ψ := by
  ext idx
  obtain ⟨⟨x,k⟩,z⟩ := idx
  by_cases h : x = a
  · simp [query_apply, h]
  · simp [query_apply, h, same x h]

theorem projectAddress_comm [DecidableEq X] (a b : X) :
    (projectAddress a : Gate X w W).comp (projectAddress b) = (projectAddress b).comp (projectAddress a) := by
  ext ψ idx
  change projectAddress a (projectAddress b ψ) idx = projectAddress b (projectAddress a ψ) idx
  by_cases ha : idx.1.1 = a <;> by_cases hb : idx.1.1 = b <;> simp [ha, hb]

theorem projectAddress_disjoint [DecidableEq X] {a b : X} (distinct : a ≠ b) :
    (projectAddress a : Gate X w W).comp (projectAddress b) = 0 := by
  ext ψ idx
  change projectAddress a (projectAddress b ψ) idx = 0
  by_cases ha : idx.1.1 = a
  · simp [ha, distinct]
  · simp [ha]

theorem projectAddress_sum [DecidableEq X] (ψ : Space X w W) :
    ∑ a, ‖projectAddress a ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, projectAddress_apply]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single x.1.1]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- The projection and table selectors of a measured query choice. -/
@[expose] def observes {q : Nat} (c : Choice q) (i : Nat) : Prop :=
  match c with
  | none => False
  | some (cut, _) => i = cut.val

instance {q : Nat} (c : Choice q) (i : Nat) : Decidable (observes c i) := by
  cases c <;> unfold observes <;> infer_instance

@[expose] def installed {q : Nat} (c : Choice q) (i : Nat) : Prop :=
  match c with
  | none => False
  | some (cut, before) => cut.val < i ∨ (i = cut.val ∧ before = true)

instance {q : Nat} (c : Choice q) (i : Nat) : Decidable (installed c i) := by
  cases c <;> unfold installed <;> infer_instance

theorem choose_eq {q : Nat} (base top : Nat → Gate X w W) (project : Gate X w W)
    (c : Choice q) (i : Nat) : choose base top project c i =
      let op := if installed c i then top i else base i
      if observes c i then op.comp project else op := by
  cases c with
  | none => simp [choose, installed, observes]
  | some c =>
    obtain ⟨j,b⟩ := c
    rcases lt_trichotomy i j.val with h | h | h
    · simp [choose, switch, observes, installed, h, h.ne, not_lt_of_gt h]
    · subst i
      cases b <;> simp [choose, switch, observes, installed]
    · simp [choose, switch, observes, installed, h, h.ne', not_lt_of_gt h]

private theorem choose_delta_project {q : Nat} (base top base' top' : Nat → Gate X w W)
    (p r : Gate X w W) (comm : p.comp r = r.comp p) (c : Choice q)
    {i : Nat}
    (bLaw : ∀ u, base' i (r u) - base i (r u) = base' i u - base i u)
    (tLaw : ∀ u, top' i (r u) - top i (r u) = top' i u - top i u) (u : Space X w W) :
    choose base' top' p c i (r u) - choose base top p c i (r u) =
      choose base' top' p c i u - choose base top p c i u := by
  rw [choose_eq, choose_eq]
  have atU : p (r u) = r (p u) := DFunLike.congr_fun comm u
  by_cases observed : observes c i <;> by_cases program : installed c i <;>
    simp only [observed, program, ↓reduceIte, LinearMap.comp_apply, atU, bLaw, tLaw]

variable {V : Type} [DecidableEq X]

noncomputable def encodedQuery (encode : V → BitVec w) (H : X → V) : Nat → Gate X w W :=
  fun _ => (Hybrid.queryGate (encode ∘ H)).toLinearEquiv.toLinearMap

private theorem encodedQuery_delta (encode : V → BitVec w) (H G : X → V) (a : X)
    (same : ∀ x, x ≠ a → G x = H x) (i : Nat) (ψ : Space X w W) :
    encodedQuery encode G i (projectAddress a ψ) - encodedQuery encode H i (projectAddress a ψ) =
    encodedQuery encode G i ψ - encodedQuery encode H i ψ :=
  query_delta_project (encode ∘ H) (encode ∘ G) a (fun x hx => congrArg encode (same x hx)) ψ

/-- Choose the interval and measurement for each address. `none` records
that address only in the final output. The oracle used for all other rows is
the original shared table. -/
noncomputable def twoChoice {q : Nat} (encode : V → BitVec w) (H : X → V)
    (a b : X) (u v : V) (ca cb : Choice q) : Nat → Gate X w W :=
  let base := choose (encodedQuery encode H) (encodedQuery encode (Function.update H a u)) (projectAddress a) ca
  let Hb := Function.update H b v
  let top := choose (encodedQuery encode Hb) (encodedQuery encode (Function.update Hb a u)) (projectAddress a) ca
  choose base top (projectAddress b) cb

/-- A fixed ordered pair of distinct addresses incurs a `(2Q+1)^4` loss
from the two uniformly selected choices, retaining the entire measured
history. The table update in the left experiment installs both values. -/
theorem twoChoice_energy {T : Type} [Fintype T] (p : Schedule X w W T)
    (encode : V → BitVec w) (H : X → V) {a b : X} (_distinct : a ≠ b)
    (u v : V) (ψ : Space X w W) (t : T) :
    ‖branch (encode ∘ Function.update (Function.update H b v) a u) ψ p t‖ ^ 2 ≤
      (2 * (queries p : ℝ) + 1) ^ 2 *
        ∑ ca : Choice (queries p), ∑ cb : Choice (queries p),
          ‖mixedBranch (twoChoice encode H a b u v ca cb) ψ p t‖ ^ 2 := by
  let Hb := Function.update H b v
  let Ha := Function.update H a u
  let Hab := Function.update Hb a u
  let factor := 2 * (queries p : ℝ) + 1
  have fromB : ∀ x, x ≠ a → Hab x = Hb x := fun x h => Function.update_of_ne h u Hb
  have fromA (x : X) (h : x ≠ b) : Hab x = Ha x := by
    by_cases ha : x = a
    · subst x
      simp [Hab, Ha]
    · simp [Hab, Ha, Hb, h, ha]
  rw [← mixedBranch_const]
  change ‖mixedBranch (encodedQuery encode Hab) ψ p t‖ ^ 2 ≤ _
  calc
    _ ≤ factor * ∑ ca : Choice (queries p),
          ‖mixedBranch (choose (encodedQuery encode Hb) (encodedQuery encode Hab) (projectAddress a) ca) ψ p t‖ ^ 2 :=
      switch_energy p _ _ _ (fun i _ => encodedQuery_delta encode Hb Hab a fromB i) ψ t
    _ ≤ factor * ∑ ca : Choice (queries p), factor * ∑ cb : Choice (queries p),
          ‖mixedBranch (twoChoice encode H a b u v ca cb) ψ p t‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun ca _ => ?_) (by dsimp [factor]; positivity)
      refine switch_energy p _ _ _ (fun i _ => ?_) ψ t
      exact choose_delta_project _ _ _ _ _ _ (projectAddress_comm a b) ca
        (encodedQuery_delta encode H Hb b (fun x h => Function.update_of_ne h v H) i)
        (encodedQuery_delta encode Ha Hab b fromA i)
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, pow_two]

theorem twoChoice_swap {q : Nat} (encode : V → BitVec w) (H : X → V)
    {a b : X} (distinct : a ≠ b) (u v : V) (ca cb : Choice q) :
    (twoChoice encode H a b u v ca cb : Nat → Gate X w W) = twoChoice encode H b a v u cb ca := by
  have commute (g : Gate X w W) :
      (g.comp (projectAddress a)).comp (projectAddress b) =
        (g.comp (projectAddress b)).comp (projectAddress a) := by
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, projectAddress_comm a b]
  funext i
  simp only [twoChoice, choose_eq]
  by_cases oa : observes ca i <;> by_cases ob : observes cb i <;>
    by_cases ia : installed ca i <;> by_cases ib : installed cb i <;>
    simp only [oa, ob, ia, ib, ↓reduceIte, Function.update_comm distinct u v H, commute]

omit [DecidableEq X] in
theorem mixedBranch_zero_at {T : Type} [Fintype T] (p : Schedule X w W T)
    (op : Nat → Gate X w W) (j : Nat) (occurs : j < queries p) (zero : op j = 0)
    (ψ : Space X w W) (t : T) : mixedBranch op ψ p t = 0 := by
  induction p with
  | start => simp [queries] at occurs
  | localStep p emit ih => obtain ⟨t,o⟩ := t; simp only [mixedBranch, ih occurs t, map_zero]
  | slot p prepare emit ih =>
    obtain ⟨t,o⟩ := t
    have bound : j ≤ queries p := by simpa [queries, Nat.lt_succ_iff] using occurs
    rcases lt_or_eq_of_le bound with prior | atSlot
    · simp only [mixedBranch, ih prior t, map_zero]
    · simp only [mixedBranch, ← atSlot, zero, LinearMap.zero_apply, map_zero]

theorem twoChoice_tie_zero {T : Type} [Fintype T] (p : Schedule X w W T)
    (encode : V → BitVec w) (H : X → V) {a b : X} (distinct : a ≠ b)
    (u v : V) (i : Fin (queries p)) (beforeA beforeB : Bool) (ψ : Space X w W) (t : T) :
    mixedBranch (twoChoice encode H a b u v (some (i,beforeA)) (some (i,beforeB))) ψ p t = 0 := by
  apply mixedBranch_zero_at p _ i i.isLt _ ψ t
  cases beforeA <;> cases beforeB <;>
    simp [twoChoice, choose, switch, LinearMap.comp_assoc, projectAddress_disjoint distinct]

end Expansion

section Mass

variable {X V W : Type} {w : Nat} [Fintype X] [Fintype W]
variable {T : Type} [Fintype T]

private theorem query_norm (encode : V → BitVec w) (H : X → V) (i : Nat) (u : Space X w W) :
    ‖encodedQuery encode H i u‖ = ‖u‖ :=
  (Hybrid.queryGate (encode ∘ H)).norm_map u

@[expose] noncomputable def mass (p : Schedule X w W T) (op : Nat → Gate X w W) (ψ : Space X w W) : ℝ :=
  ∑ t, ‖mixedBranch op ψ p t‖ ^ 2

theorem mass_local {Q : Type} [Fintype Q] (p : Schedule X w W T) (op : Nat → Gate X w W)
    (ψ : Space X w W) (emit : Interaction.Activation Q T (Basis X w W)) :
    mass (.localStep p emit) op ψ = mass p op ψ := by
  simp only [mass, Fintype.sum_prod_type, mixedBranch]
  apply sum_congr rfl
  intro t _
  simpa only [ClassicalPort.emit, LinearIsometry.norm_map] using
    ClassicalPort.sum_weight (emit t (mixedBranch op ψ p t))

theorem mass_slot {Q : Type} [Fintype Q] (p : Schedule X w W T) (op : Nat → Gate X w W)
    (ψ : Space X w W) (prepare : T → Space X w W →ₗᵢ[ℂ] Space X w W)
    (emit : Interaction.Activation Q T (Basis X w W)) :
    mass (.slot p prepare emit) op ψ = ∑ t, ‖op (queries p) (prepare t (mixedBranch op ψ p t))‖ ^ 2 := by
  simp only [mass, Fintype.sum_prod_type, mixedBranch]
  apply sum_congr rfl
  intro t _
  simpa only [ClassicalPort.emit, LinearIsometry.norm_map] using
    ClassicalPort.sum_weight (emit t (op (queries p) (prepare t (mixedBranch op ψ p t))))

theorem mass_const (p : Schedule X w W T) (encode : V → BitVec w) (H : X → V) (ψ : Space X w W) :
    mass p (encodedQuery encode H) ψ = ‖ψ‖ ^ 2 := by
  unfold mass
  change (∑ t, ‖mixedBranch (fun _ => (Hybrid.queryGate (encode ∘ H)).toLinearEquiv.toLinearMap) ψ p t‖ ^ 2) = _
  simp only [mixedBranch_const, branch_total]

variable [DecidableEq X]

/-- Sum every measured row at the chosen slot, then continue using the
table updated at that row. Complete suffixes preserve each branch weight. -/
theorem switch_mass (p : Schedule X w W T) (encode : V → BitVec w) (H : X → V) (value : V)
    (ψ : Space X w W) (cut : Nat) (before : Bool) (occurs : cut < queries p) :
    (∑ a : X, mass p (switch (encodedQuery encode H) (encodedQuery encode (Function.update H a value))
      (projectAddress a) cut before) ψ) = ‖ψ‖ ^ 2 := by
  let s (a : X) := switch (encodedQuery encode H : Nat → Gate X w W)
    (encodedQuery encode (Function.update H a value)) (projectAddress a) cut before
  induction p with
  | start => simp [queries] at occurs
  | localStep p emit ih =>
    change (∑ a, mass (.localStep p emit) (s a) ψ) = _
    simp only [mass_local]
    exact ih occurs
  | slot p prepare emit ih =>
    let j := queries p
    change cut < j + 1 at occurs
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ occurs) with h | h
    · change (∑ a, mass (.slot p prepare emit) (s a) ψ) = _
      have tail (a : X) : mass (.slot p prepare emit) (s a) ψ = mass p (s a) ψ := by
        rw [mass_slot, mass]
        apply sum_congr rfl
        intro t _
        have h' : cut < queries p := h
        simp only [s, switch_late _ _ _ _ _ h', query_norm, LinearIsometry.norm_map]
      simp only [tail]
      exact ih h
    · have beforeCut (a : X) (t : _) :
          mixedBranch (s a) ψ p t = mixedBranch (encodedQuery encode H) ψ p t := by
        apply mixedBranch_congr p _
        intro i hi
        simp [s, switch, h, j, hi]
      have last (a : X) (t : _) :
          ‖s a (queries p) (prepare t (mixedBranch (s a) ψ p t))‖ ^ 2 =
          ‖projectAddress a (prepare t (mixedBranch (encodedQuery encode H) ψ p t))‖ ^ 2 := by
        rw [beforeCut]
        have atCut : queries p = cut := h.symm
        rw [atCut]
        cases before <;> simp [s, switch, query_norm]
      change (∑ a : X, mass (.slot p prepare emit) (s a) ψ) = _
      simp only [mass_slot, last]
      rw [sum_comm]
      simpa only [projectAddress_sum, LinearIsometry.norm_map, mass] using mass_const p encode H ψ

@[expose] noncomputable def fixedSwitch (encode : V → BitVec w) (H : X → V) (a : X)
    (u : V) (i : Nat) (before : Bool) : Nat → Gate X w W :=
  switch (encodedQuery encode H) (encodedQuery encode (Function.update H a u)) (projectAddress a) i before

private noncomputable def doubleSwitch (encode : V → BitVec w) (H : X → V) (a b : X)
    (u v : V) (i j : Nat) (beforeA beforeB : Bool) : Nat → Gate X w W :=
  switch (fixedSwitch encode H a u i beforeA) (fixedSwitch encode (Function.update H b v) a u i beforeA)
    (projectAddress b) j beforeB

private theorem fixedSwitch_after (encode : V → BitVec w) (H : X → V) (a : X) (u : V)
    (i l : Nat) (before : Bool) (after : i < l) (φ : Space X w W) :
    ‖fixedSwitch encode H a u i before l φ‖ = ‖φ‖ := by
  unfold fixedSwitch
  rw [switch_late _ _ _ _ _ after, query_norm]

/-- Condition on the first measured address. Summing over the later address
removes its projection and its programmed value entirely. This statement
covers arbitrary measurements before, between and after both query cuts. -/
theorem twoChoice_later_mass (p : Schedule X w W T) (encode : V → BitVec w) (H : X → V)
    (a : X) (u v : V) (ψ : Space X w W) {q : Nat} (i j : Fin q)
    (beforeA beforeB : Bool) (order : i.val < j.val) (occurs : j.val < queries p) :
    (∑ b, mass p (twoChoice encode H a b u v (some (i,beforeA)) (some (j,beforeB))) ψ) =
      mass p (fixedSwitch encode H a u i beforeA) ψ := by
  let first := fixedSwitch (W := W) encode H a u i beforeA
  let both (b : X) := doubleSwitch (W := W) encode H a b u v i j beforeA beforeB
  change (∑ b, mass p (both b) ψ) = mass p first ψ
  induction p with
  | start => simp [queries] at occurs
  | localStep p emit ih =>
    simp only [mass_local]
    exact ih occurs
  | slot p prepare emit ih =>
    let l := queries p
    change j.val < l + 1 at occurs
    have early : i.val < queries p := by omega
    have firstWeight : mass (.slot p prepare emit) first ψ = mass p first ψ := by
      rw [mass_slot, mass]
      apply sum_congr rfl
      intro t _
      simp only [first, fixedSwitch_after _ _ _ _ _ _ _ early, LinearIsometry.norm_map]
    rw [firstWeight]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ occurs) with later | last
    · have later' : j.val < queries p := later
      have tail (b : X) : mass (.slot p prepare emit) (both b) ψ = mass p (both b) ψ := by
        rw [mass_slot, mass]
        apply sum_congr rfl
        intro t _
        have top : both b (queries p) = fixedSwitch encode (Function.update H b v) a u i beforeA (queries p) :=
          switch_late _ _ _ _ _ later'
        simp only [top, fixedSwitch_after _ _ _ _ _ _ _ early, LinearIsometry.norm_map]
      simp only [tail]
      exact ih later
    · have atCut : queries p = j.val := last.symm
      have prior (b : X) (t : _) : mixedBranch (both b) ψ p t = mixedBranch first ψ p t := by
        apply mixedBranch_congr p _
        intro k hk
        have hk' : k < j.val := atCut ▸ hk
        simp only [both, doubleSwitch, switch, hk', ↓reduceIte, first]
      have hit (b : X) (t : _) : ‖both b (queries p) (prepare t (mixedBranch (both b) ψ p t))‖ ^ 2 =
          ‖projectAddress b (prepare t (mixedBranch first ψ p t))‖ ^ 2 := by
        rw [prior b t, atCut]
        cases beforeB <;> simp [both, doubleSwitch, switch, fixedSwitch_after, order]
      simp only [mass_slot, hit]
      rw [sum_comm]
      simp only [projectAddress_sum, LinearIsometry.norm_map, mass]

end Mass

section Probability

open scoped Classical

variable {X V W T : Type} {w : Nat} [Fintype X] [Fintype W] [Fintype T] [DecidableEq X]

/-- The two measured addresses must agree with the actual output packet.
Each key test uses the programmed answer at the opposite address. -/
@[expose] noncomputable def choiceBad (p : Schedule X w W T) (encode : V → BitVec w)
    (ψ : Space X w W) (out : T → Option (X × X)) (bad : X → V → Prop)
    (H : X → V) (u v : V) (ca cb : Choice (queries p)) : ℝ := by
  classical
  exact ∑ t, match out t with
    | none => 0
    | some (a,b) => if a ≠ b ∧ bad a v ∧ bad b u then
        ‖mixedBranch (twoChoice encode H a b u v ca cb) ψ p t‖ ^ 2 else 0

theorem choiceBad_swap (p : Schedule X w W T) (encode : V → BitVec w)
    (ψ : Space X w W) (out : T → Option (X × X)) (bad : X → V → Prop)
    (H : X → V) (u v : V) (ca cb : Choice (queries p)) :
    choiceBad p encode ψ out bad H u v ca cb =
      choiceBad p encode ψ (fun t => (out t).map Prod.swap) bad H v u cb ca := by
  classical
  unfold choiceBad
  apply sum_congr rfl
  intro t _
  cases h : out t with
  | none => simp [h]
  | some ab =>
    rcases ab with ⟨a,b⟩
    simp only [h, Option.map_some, Prod.swap_prod_mk]
    by_cases dist : a = b
    · simp [dist]
    · rw [twoChoice_swap encode H dist]
      simp [dist, Ne.symm dist, and_comm]

private theorem choiceBad_dominated {I : Type} [Fintype I] (p : Schedule X w W T)
    (encode : V → BitVec w) (ψ : Space X w W) (out : T → Option (X × X)) (bad : X → V → Prop)
    (H : X → V) (u v : V) (ca cb : Choice (queries p))
    (index : X → X → I) (left : I → X) (left_eq : ∀ a b, left (index a b) = a)
    (op : I → Nat → Gate X w W)
    (gate_eq : ∀ a b, twoChoice encode H a b u v ca cb = op (index a b)) :
    choiceBad p encode ψ out bad H u v ca cb ≤ ∑ i, if bad (left i) v then mass p (op i) ψ else 0 := by
  classical
  let weight (t : T) (i : I) := if bad (left i) v then ‖mixedBranch (op i) ψ p t‖ ^ 2 else 0
  have nonneg (t : T) (i : I) : 0 ≤ weight t i := by unfold weight; split <;> positivity
  unfold choiceBad
  calc
    _ ≤ ∑ t, ∑ i, weight t i := by
      refine sum_le_sum fun t _ => ?_
      cases h : out t with
      | none => exact sum_nonneg (fun i _ => nonneg t i)
      | some ab =>
        rcases ab with ⟨a,b⟩
        dsimp only
        by_cases hit : a ≠ b ∧ bad a v ∧ bad b u
        · rw [ite_eq_left hit, gate_eq]
          have one : ‖mixedBranch (op (index a b)) ψ p t‖ ^ 2 = weight t (index a b) := by
            simp [weight, left_eq, hit.2.1]
          rw [one]
          exact single_le_sum (fun i _ => nonneg t i) (mem_univ _)
        · rw [ite_eq_right hit]
          exact sum_nonneg (fun i _ => nonneg t i)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      by_cases hit : bad (left i) v <;> simp [weight, hit, mass]

@[simp] theorem twoChoice_none {q : Nat} (encode : V → BitVec w) (H : X → V)
    (a b : X) (u v : V) : (twoChoice (W := W) encode H a b u v (none : Choice q) none) =
      encodedQuery encode H := by simp [twoChoice, choose]

@[simp] theorem twoChoice_terminal {q : Nat} (encode : V → BitVec w) (H : X → V)
    (a b : X) (u v : V) (i : Fin q) (before : Bool) :
    twoChoice (W := W) encode H a b u v (some (i,before)) none = fixedSwitch encode H a u i before := by
  simp [twoChoice, choose, fixedSwitch]

variable [Fintype V]

omit [Fintype X] [DecidableEq X] in
private theorem mean_mark {I : Type} [Fintype I] (bad : X → V → Prop) (left : I → X)
    (weight : I → ℝ) (density : ℝ) (law : ∀ a, (𝔼 v : V, if bad a v then (1 : ℝ) else 0) = density) :
    (𝔼 v : V, ∑ i, if bad (left i) v then weight i else 0) = density * ∑ i, weight i := by
  classical
  rw [Finset.expect_sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have eq (v : V) : (if bad (left i) v then weight i else 0) =
      weight i * (if bad (left i) v then (1 : ℝ) else 0) := by split <;> simp
  simp_rw [eq]
  rw [← Finset.mul_expect, law, mul_comm]

private theorem mean_fixedSwitch (p : Schedule X w W T) (encode : V → BitVec w)
    (ψ : Space X w W) (bad : X → V → Prop) (H : X → V) (u : V) (i : Fin (queries p))
    (bi : Bool) (density : ℝ) (law : ∀ a, (𝔼 v : V, if bad a v then (1 : ℝ) else 0) = density) :
    (𝔼 v : V, ∑ a, if bad a v then mass p (fixedSwitch encode H a u i bi) ψ else 0) = density * ‖ψ‖ ^ 2 := by
  have h := mean_mark bad id (fun a => mass p (fixedSwitch encode H a u i bi) ψ) density law
  dsimp only [id] at h
  rw [h]
  congr 1
  exact switch_mass p encode H u ψ i bi i.isLt

private theorem mean_choice_ordered (p : Schedule X w W T) (encode : V → BitVec w)
    (ψ : Space X w W) (out : T → Option (X × X)) (bad : X → V → Prop) (H : X → V)
    (u : V) (i j : Fin (queries p)) (bi bj : Bool) (order : i.val < j.val)
    (density : ℝ) (law : ∀ a, (𝔼 v : V, if bad a v then (1 : ℝ) else 0) = density) :
    (𝔼 v : V, choiceBad p encode ψ out bad H u v (some (i,bi)) (some (j,bj))) ≤ density * ‖ψ‖ ^ 2 := by
  classical
  let score (v : V) (a b : X) := twoChoice (W := W) encode H a b u v (some (i,bi)) (some (j,bj))
  have each (v : V) : choiceBad p encode ψ out bad H u v (some (i,bi)) (some (j,bj)) ≤
      ∑ a, if bad a v then mass p (fixedSwitch encode H a u i bi) ψ else 0 := by
    have h := choiceBad_dominated p encode ψ out bad H u v (some (i,bi)) (some (j,bj))
      Prod.mk Prod.fst (fun _ _ => rfl) (fun ab => score v ab.1 ab.2) (fun _ _ => rfl)
    rw [Fintype.sum_prod_type] at h
    refine h.trans_eq (sum_congr rfl fun a _ => ?_)
    by_cases ha : bad a v
    · simp only [ha, ↓reduceIte]
      exact twoChoice_later_mass p encode H a u v ψ i j bi bj order j.isLt
    · simp [ha]
  calc
    _ ≤ 𝔼 v : V, ∑ a, if bad a v then mass p (fixedSwitch encode H a u i bi) ψ else 0 :=
      Finset.expect_le_expect fun v _ => each v
    _ = _ := mean_fixedSwitch p encode ψ bad H u i bi density law

private theorem mean_choice_terminal (p : Schedule X w W T) (encode : V → BitVec w)
    (ψ : Space X w W) (out : T → Option (X × X)) (bad : X → V → Prop) (H : X → V)
    (u : V) (i : Fin (queries p)) (bi : Bool)
    (density : ℝ) (law : ∀ a, (𝔼 v : V, if bad a v then (1 : ℝ) else 0) = density) :
    (𝔼 v : V, choiceBad p encode ψ out bad H u v (some (i,bi)) none) ≤ density * ‖ψ‖ ^ 2 := by
  classical
  calc
    _ ≤ 𝔼 v : V, ∑ a, if bad a v then mass p (fixedSwitch encode H a u i bi) ψ else 0 :=
      Finset.expect_le_expect fun v _ => choiceBad_dominated p encode ψ out bad H u v (some (i,bi)) none
        (fun a _ => a) id (fun _ _ => rfl) (fun a => fixedSwitch encode H a u i bi)
        (fun a b => twoChoice_terminal encode H a b u v i bi)
    _ = _ := mean_fixedSwitch p encode ψ bad H u i bi density law

private theorem mean_choice_none_none (p : Schedule X w W T) (encode : V → BitVec w)
    (ψ : Space X w W) (out : T → Option (X × X)) (bad : X → V → Prop) (H : X → V) (u : V)
    (density : ℝ) (nonneg : 0 ≤ density)
    (law : ∀ a, (𝔼 v : V, if bad a v then (1 : ℝ) else 0) = density) :
    (𝔼 v : V, choiceBad p encode ψ out bad H u v none none) ≤ density * ‖ψ‖ ^ 2 := by
  classical
  rw [← mass_const p encode H ψ]
  unfold choiceBad mass
  simp only [twoChoice_none]
  rw [Finset.expect_sum_comm, mul_sum]
  refine sum_le_sum fun t _ => ?_
  let m := ‖mixedBranch (encodedQuery encode H) ψ p t‖ ^ 2
  cases h : out t with
  | none =>
    change (𝔼 _ : V, (0 : ℝ)) ≤ density * m
    simp only [Finset.expect_const_zero]
    positivity
  | some ab =>
    rcases ab with ⟨a,b⟩
    calc
      _ ≤ 𝔼 v : V, m * (if bad a v then (1 : ℝ) else 0) := by
        refine Finset.expect_le_expect fun v _ => ?_
        change (if a ≠ b ∧ bad a v ∧ bad b u then m else 0) ≤ m * (if bad a v then 1 else 0)
        by_cases hit : a ≠ b ∧ bad a v ∧ bad b u
        · rw [ite_eq_left hit, ite_eq_left hit.2.1, mul_one]
        · rw [ite_eq_right hit]
          exact mul_nonneg (sq_nonneg _) (by split <;> norm_num)
      _ = _ := by rw [← Finset.mul_expect, law, mul_comm]

omit [Fintype V] in
private theorem choiceBad_equal_slot (p : Schedule X w W T) (encode : V → BitVec w)
    (ψ : Space X w W) (out : T → Option (X × X)) (bad : X → V → Prop) (H : X → V)
    (u v : V) (i : Fin (queries p)) (bi bj : Bool) :
    choiceBad p encode ψ out bad H u v (some (i,bi)) (some (i,bj)) = 0 := by
  classical
  unfold choiceBad
  apply sum_eq_zero
  intro t _
  cases h : out t with
  | none => rfl
  | some ab =>
    rcases ab with ⟨a,b⟩
    by_cases eq : a = b
    · simp [eq]
    · simp [twoChoice_tie_zero p encode H eq u v i bi bj ψ t]

private theorem mean_choice_swap (p : Schedule X w W T) (encode : V → BitVec w)
    (ψ : Space X w W) (out : T → Option (X × X)) (bad : X → V → Prop) (H : X → V)
    (ca cb : Choice (queries p)) :
    (𝔼 u : V, 𝔼 v : V, choiceBad p encode ψ out bad H u v ca cb) =
      𝔼 u : V, 𝔼 v : V, choiceBad p encode ψ (fun t => (out t).map Prod.swap) bad H u v cb ca := by
  calc
    _ = 𝔼 u : V, 𝔼 v : V, choiceBad p encode ψ (fun t => (out t).map Prod.swap) bad H v u cb ca := by
      congr 1
      funext u
      congr 1
      funext v
      exact choiceBad_swap p encode ψ out bad H u v ca cb
    _ = _ := Finset.expect_comm univ univ _

/-- Each actual ordered pair of query choices costs at most one fresh-answer
test. If a choice is terminal its address comes from the measured output.
Coincident query slots have zero weight on distinct output addresses. -/
theorem mean_choice_bound [Nonempty V] (p : Schedule X w W T) (encode : V → BitVec w)
    (ψ : Space X w W) (out : T → Option (X × X)) (bad : X → V → Prop) (H : X → V)
    (ca cb : Choice (queries p)) (density : ℝ) (nonneg : 0 ≤ density)
    (law : ∀ a, (𝔼 v : V, if bad a v then (1 : ℝ) else 0) = density) :
    (𝔼 u : V, 𝔼 v : V, choiceBad p encode ψ out bad H u v ca cb) ≤ density * ‖ψ‖ ^ 2 := by
  cases ca with
  | none =>
    cases cb with
    | none => exact Finset.expect_le univ_nonempty fun u _ =>
        mean_choice_none_none p encode ψ out bad H u density nonneg law
    | some right =>
      rcases right with ⟨j,bj⟩
      rw [mean_choice_swap]
      exact Finset.expect_le univ_nonempty fun u _ => mean_choice_terminal p encode ψ _ bad H u j bj density law
  | some left =>
    rcases left with ⟨i,bi⟩
    cases cb with
    | none => exact Finset.expect_le univ_nonempty fun u _ =>
        mean_choice_terminal p encode ψ out bad H u i bi density law
    | some right =>
      rcases right with ⟨j,bj⟩
      rcases lt_trichotomy i.val j.val with earlier | equal | later
      · exact Finset.expect_le univ_nonempty fun u _ =>
          mean_choice_ordered p encode ψ out bad H u i j bi bj earlier density law
      · obtain rfl : i = j := Fin.ext equal
        simp only [choiceBad_equal_slot, Finset.expect_const_zero]
        positivity
      · rw [mean_choice_swap]
        exact Finset.expect_le univ_nonempty fun u _ =>
          mean_choice_ordered p encode ψ _ bad H u j i bj bi later density law

/-- Score the actual measured output against the two reconstructed keys
from the same unmodified table that drove the execution. -/
@[expose] noncomputable def oracleBad (p : Schedule X w W T) (encode : V → BitVec w)
    (ψ : Space X w W) (out : T → Option (X × X)) (bad : X → V → Prop) (H : X → V) : ℝ :=
  ∑ t, match out t with
  | none => 0
  | some (a,b) => if a ≠ b ∧ bad a (H b) ∧ bad b (H a) then
      ‖branch (encode ∘ H) ψ p t‖ ^ 2 else 0

private noncomputable def programmedBad (p : Schedule X w W T) (encode : V → BitVec w)
    (ψ : Space X w W) (out : T → Option (X × X)) (bad : X → V → Prop) (H : X → V) (u v : V) : ℝ :=
  ∑ t, match out t with
  | none => 0
  | some (a,b) => if a ≠ b ∧ bad a v ∧ bad b u then
      ‖branch (encode ∘ Function.update (Function.update H b v) a u) ψ p t‖ ^ 2 else 0

omit [Fintype W] [Fintype T] in
private theorem mean_update [Nonempty V] (a : X) (f : (X → V) → ℝ) :
    (𝔼 H : X → V, f H) = 𝔼 H : X → V, 𝔼 u : V, f (Function.update H a u) := by
  have h := TableRefresh.expect_swap_tables a (fun _ H => f H)
  simpa only [← Finset.univ_product_univ, Finset.expect_product, Fintype.expect_const] using h.symm

omit [Fintype W] [Fintype T] in
private theorem mean_update_pair [Nonempty V] (a b : X) (f : (X → V) → ℝ) :
    (𝔼 H : X → V, f H) = 𝔼 H : X → V, 𝔼 u : V, 𝔼 v : V,
      f (Function.update (Function.update H b v) a u) := by
  calc
    _ = 𝔼 H : X → V, 𝔼 u : V, f (Function.update H a u) := mean_update a f
    _ = 𝔼 H : X → V, 𝔼 v : V, 𝔼 u : V, f (Function.update (Function.update H b v) a u) :=
      mean_update b _
    _ = _ := by
      congr 1
      funext H
      exact Finset.expect_comm univ univ _

private theorem mean_oracleBad [Nonempty V] (p : Schedule X w W T) (encode : V → BitVec w)
    (ψ : Space X w W) (out : T → Option (X × X)) (bad : X → V → Prop) :
    (𝔼 H : X → V, oracleBad p encode ψ out bad H) =
      𝔼 H : X → V, 𝔼 u : V, 𝔼 v : V, programmedBad p encode ψ out bad H u v := by
  unfold oracleBad programmedBad
  simp only [Finset.expect_sum_comm]
  refine sum_congr rfl fun t _ => ?_
  cases h : out t with
  | none => simp
  | some ab =>
    rcases ab with ⟨a,b⟩
    by_cases distinct : a ≠ b
    · have eq := mean_update_pair a b (fun H => if a ≠ b ∧ bad a (H b) ∧ bad b (H a) then
          ‖branch (encode ∘ H) ψ p t‖ ^ 2 else 0)
      simpa [distinct, Ne.symm distinct] using eq
    · simp [distinct]

omit [Fintype V] in
private theorem programmedBad_energy (p : Schedule X w W T) (encode : V → BitVec w)
    (ψ : Space X w W) (out : T → Option (X × X)) (bad : X → V → Prop) (H : X → V) (u v : V) :
    programmedBad p encode ψ out bad H u v ≤
      (2 * (queries p : ℝ) + 1) ^ 2 * ∑ ca : Choice (queries p), ∑ cb : Choice (queries p),
        choiceBad p encode ψ out bad H u v ca cb := by
  classical
  let weight (t : T) (ca cb : Choice (queries p)) := match out t with
    | none => (0 : ℝ)
    | some (a,b) => if a ≠ b ∧ bad a v ∧ bad b u then
        ‖mixedBranch (twoChoice encode H a b u v ca cb) ψ p t‖ ^ 2 else 0
  let d := (2 * (queries p : ℝ) + 1) ^ 2
  change programmedBad p encode ψ out bad H u v ≤ d * ∑ ca : Choice (queries p), ∑ cb : Choice (queries p), ∑ t, weight t ca cb
  have reindex : (∑ ca : Choice (queries p), ∑ cb : Choice (queries p), ∑ t, weight t ca cb) =
      ∑ t, ∑ ca : Choice (queries p), ∑ cb : Choice (queries p), weight t ca cb := by
    calc
      _ = ∑ ca : Choice (queries p), ∑ t, ∑ cb : Choice (queries p), weight t ca cb :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  rw [reindex, Finset.mul_sum]
  unfold programmedBad
  refine sum_le_sum fun t _ => ?_
  cases h : out t with
  | none => simp [weight, h]
  | some ab =>
    rcases ab with ⟨a,b⟩
    by_cases hit : a ≠ b ∧ bad a v ∧ bad b u
    · simp only [weight, h, ite_eq_left hit]
      exact twoChoice_energy p encode H hit.1 u v ψ t
    · simp [weight, h, ite_eq_right hit]

/-- Two adaptively chosen distinct addresses in a shared uniform oracle.
Every query is charged, including queries before any classical packet. -/
theorem oracleBad_bound [Nonempty V] (p : Schedule X w W T) (encode : V → BitVec w)
    (ψ : Space X w W) (out : T → Option (X × X)) (bad : X → V → Prop) (density : ℝ)
    (nonneg : 0 ≤ density) (law : ∀ a, (𝔼 v : V, if bad a v then (1 : ℝ) else 0) = density) :
    (𝔼 H : X → V, oracleBad p encode ψ out bad H) ≤
      (2 * (queries p : ℝ) + 1) ^ 4 * density * ‖ψ‖ ^ 2 := by
  let d := 2 * (queries p : ℝ) + 1
  have card : (Fintype.card (Choice (queries p)) : ℝ) = d := by simp [Choice, d, mul_comm, add_comm]
  rw [mean_oracleBad]
  calc
    _ ≤ 𝔼 H : X → V, 𝔼 u : V, 𝔼 v : V,
        d ^ 2 * ∑ ca : Choice (queries p), ∑ cb : Choice (queries p), choiceBad p encode ψ out bad H u v ca cb :=
      Finset.expect_le_expect fun H _ => Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ =>
        programmedBad_energy p encode ψ out bad H u v
    _ = d ^ 2 * ∑ ca : Choice (queries p), ∑ cb : Choice (queries p),
        (𝔼 H : X → V, 𝔼 u : V, 𝔼 v : V, choiceBad p encode ψ out bad H u v ca cb) := by
      simp only [← Finset.mul_expect, Finset.expect_sum_comm]
    _ ≤ d ^ 2 * ∑ _ca : Choice (queries p), ∑ _cb : Choice (queries p), density * ‖ψ‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun ca _ => sum_le_sum fun cb _ => ?_) (sq_nonneg _)
      exact Finset.expect_le univ_nonempty fun H _ => mean_choice_bound p encode ψ out bad H ca cb density nonneg law
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, card]; dsimp only [d]; ring

end Probability

section EchoOT

open ReceiverPrefix
open scoped Classical

variable {q N n w : Nat} [Fact q.Prime] {Z T : Type} [Fintype Z] [Fintype T]

private theorem badMass_eq_oracleBad (P : Prefix q N w Z T) (encode : Key q N ↪ BitVec w)
    (ψ : Hybrid.Registers (Key q N) w Z) (A : Setup q N n) (δ : ℚ) (H : Table q N) :
    P.badMass encode ψ H A δ = oracleBad P.schedule encode ψ
      (fun t => t.2.map fun keys => (keys false, keys true)) (fun a v => ¬ Hiding A (a + v) δ) H := by
  unfold Prefix.badMass oracleBad
  apply sum_congr rfl
  intro o _
  cases h : o.2 with
  | none => simp [badFlight, h]
  | some t =>
    simp [h, badFlight, reconstructedKeys, Prefix.branch]

/-- The setup can be fixed along with arbitrary advice and a prefix selected
from that setup. Only the shared MR19 table is averaged here. -/
theorem badMass_bound (P : Prefix q N w Z T) (encode : Key q N ↪ BitVec w)
    (ψ : Hybrid.Registers (Key q N) w Z) (A : Setup q N n) (δ : ℚ) :
    (𝔼 H : Table q N, P.badMass encode ψ H A δ) ≤
      (2 * (queries P.schedule : ℝ) + 1) ^ 4 * KeyDensity.badDensity A δ * ‖ψ‖ ^ 2 := by
  have nonneg : 0 ≤ KeyDensity.badDensity A δ := by
    unfold KeyDensity.badDensity
    exact Finset.expect_nonneg fun k _ => by split <;> norm_num
  have uniform (a : Key q N) :
      (𝔼 v : Key q N, if ¬ Hiding A (a + v) δ then (1 : ℝ) else 0) = KeyDensity.badDensity A δ := by
    unfold KeyDensity.badDensity
    let shift : Key q N ≃ Key q N :=
      ⟨fun x => a + x, fun y => y - a,
        by intro x; simp [add_comm a x],
        by intro y; change a + (y - a) = y; rw [add_comm, sub_add_cancel]⟩
    exact Fintype.expect_equiv shift _ _ (fun _ => rfl)
  simp_rw [badMass_eq_oracleBad P encode ψ A δ]
  refine oracleBad_bound P.schedule encode ψ _ _ _ nonneg ?_
  intro a
  refine (Finset.expect_congr rfl (fun v _ => ?_)).trans (uniform a)
  by_cases hit : ¬ Hiding A (a + v) δ <;> simp [hit]

/-- The measured-prefix bound at the packed Echo OT parameter inequality. -/
theorem twoKeyBound (q N n security Q₁ : Nat) [Fact q.Prime] : TwoKeyBound q N n security Q₁ := by
  intro dimension w Z T _ _ encode ψ prefixFor normalized queryCap
  let δ := ((2 : ℚ) ^ security)⁻¹
  let loss := (2 * (Q₁ : ℝ) + 1) ^ 4
  unfold badProbability
  calc
    _ ≤ 𝔼 A : Setup q N n, loss * KeyDensity.badDensity A δ := by
      refine Finset.expect_le_expect fun A _ => ?_
      have h := badMass_bound (prefixFor A) encode ψ A δ
      rw [normalized, one_pow, mul_one] at h
      have hd : 0 ≤ KeyDensity.badDensity A δ := by
        unfold KeyDensity.badDensity
        exact Finset.expect_nonneg fun k _ => by split <;> norm_num
      have hQ : (queries (prefixFor A).schedule : ℝ) ≤ Q₁ := by exact_mod_cast queryCap A
      have base : 2 * (queries (prefixFor A).schedule : ℝ) + 1 ≤ 2 * (Q₁ : ℝ) + 1 := by linarith
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) base 4) hd)
    _ = loss * (𝔼 A : Setup q N n, KeyDensity.badDensity A δ) := (Finset.mul_expect _ _ _).symm
    _ ≤ _ := by
      have d := KeyDensity.mean_badDensity_le (q := q) (N := N) (n := n) security dimension
      have loss_nonneg : 0 ≤ loss := by positivity
      simpa [div_eq_mul_inv, loss] using mul_le_mul_of_nonneg_left d loss_nonneg

end EchoOT

end EchoOT.TwoKeySearch
