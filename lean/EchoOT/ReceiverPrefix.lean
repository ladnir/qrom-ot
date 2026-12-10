module

public import EchoOT.MeasuredQueries
public import EchoOT.PackedRegev
public import EchoOT.Real
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi

/-!
# The corrupt receiver's first flight

The experiment samples the public matrix and the session's MR19 table independently.
The receiver and environment can use the matrix and query the table before producing
the first address packet. The bad event requires two distinct addresses whose keys,
reconstructed from that same table, both fail the column hiding test.
-/

public section

namespace EchoOT.ReceiverPrefix

open Finset
open scoped BigOperators Classical

abbrev Setup (q N n : ℕ) := Fin N → Fin n → ZMod q
abbrev Key (q N : ℕ) := PackedRegev.Key (ZMod q) N
abbrev Table (q N : ℕ) := Key q N → Key q N
abbrev Column (q n : ℕ) := (Fin n → ZMod q) × ZMod q

/-- `none` represents a missing or rejected packet at the first-flight boundary. -/
abbrev FirstFlight (q N : ℕ) := Option (Real.Branches (Key q N))

variable {q N n : ℕ} [Fact q.Prime]

/-- The two components of one encryption column before adding its message term. -/
@[expose] def baseColumn (A : Setup q N n) (p : Key q N) (y : PackedRegev.Bits N) :
    Column q n :=
  (fun j => ∑ i, A i j * PackedRegev.bit (y i), ∑ i, p i * PackedRegev.bit (y i))

theorem packed_column {m g : ℕ} (A : Setup q N n) (p : Key q N) (D : ZMod q)
    (r : PackedRegev.Bits m) (Y : PackedRegev.CoinMatrix N (PackedRegev.Columns m g))
    (a : Fin (PackedRegev.Columns m g)) :
    let C := PackedRegev.encrypt A D p g r Y
    let c := baseColumn A p (fun i => Y i a)
    ((fun j => C.1 j a), C.2 a) =
      (c.1, c.2 + D * PackedRegev.pack g (fun j => PackedRegev.bit (r j)) a.val) := rfl

/-- Total variation between `baseColumn A p` on uniform binary coins and a uniform column. -/
@[expose] noncomputable def columnDistance (A : Setup q N n) (p : Key q N) : ℚ :=
  (∑ c : Column q n,
    |((univ.filter fun y : PackedRegev.Bits N => baseColumn A p y = c).card : ℚ) /
      Fintype.card (PackedRegev.Bits N) - (Fintype.card (Column q n) : ℚ)⁻¹|) / 2

@[expose] def Hiding (A : Setup q N n) (p : Key q N) (δ : ℚ) : Prop :=
  columnDistance A p ≤ δ

@[expose] def reconstructedKeys (H : Table q N) (t : Real.Branches (Key q N)) :
    Real.Branches (Key q N) :=
  fun b => t b + H (t (!b))

theorem reconstructedKeys_eq_real (P : Real.Primitives (Key q N)) (H : Table q N)
    (shared : P.H = H) (t : Real.Branches (Key q N)) :
    reconstructedKeys H t = Real.keys P t := by
  subst H
  rfl

@[expose] def badFlight (A : Setup q N n) (H : Table q N) (δ : ℚ) : FirstFlight q N → Prop
  | none => False
  | some t => t false ≠ t true ∧ ∀ b, ¬ Hiding A (reconstructedKeys H t b) δ

@[simp] theorem badFlight_none (A : Setup q N n) (H : Table q N) (δ : ℚ) :
    ¬ badFlight A H δ none := by simp [badFlight]

theorem badFlight_equal (A : Setup q N n) (H : Table q N) (δ : ℚ)
    (t : Real.Branches (Key q N)) (equal : t false = t true) :
    ¬ badFlight A H δ (some t) := by simp [badFlight, equal]

variable {w : ℕ} {Z T : Type} [Fintype Z] [Fintype T]

/-- The joint prefix ends with a measured packet. `T` records the prior emissions and `Z`
contains the joint workspace outside the query registers. All MR19 reads by the receiver
and environment use slots of `beforeFlight`. -/
structure Prefix (q N w : ℕ) (Z T : Type) [Fact q.Prime] [Fintype Z] [Fintype T] where
  beforeFlight : MeasuredQueries.Schedule (Key q N) w Z T
  emitFlight : Interaction.Activation (FirstFlight q N) T (MeasuredQueries.Basis (Key q N) w Z)

variable (P : Prefix q N w Z T) (encode : Key q N ↪ BitVec w)
  (ψ : Hybrid.Registers (Key q N) w Z) (H : Table q N)

@[expose] def Prefix.schedule : MeasuredQueries.Schedule (Key q N) w Z (T × FirstFlight q N) :=
  .localStep P.beforeFlight P.emitFlight

/-- The residual on a measured history and packet is the live, unnormalized state for the
continuation. The caller can use the same table `H` for its later queries. The address register
has field-vector labels and `encode` is an injective representation for XOR on the target. -/
@[expose] noncomputable def Prefix.branch (outcome : T × FirstFlight q N) :
    Hybrid.Registers (Key q N) w Z :=
  MeasuredQueries.branch (encode ∘ H) ψ P.schedule outcome

theorem Prefix.branch_total : ∑ outcome, ‖P.branch encode ψ H outcome‖ ^ 2 = ‖ψ‖ ^ 2 :=
  MeasuredQueries.branch_total P.schedule (encode ∘ H) ψ

/-- The squared norm already includes the Born weight of every preceding emission. -/
@[expose] noncomputable def Prefix.badMass (A : Setup q N n) (δ : ℚ) : ℝ :=
  ∑ outcome, if badFlight A H δ outcome.2 then ‖P.branch encode ψ H outcome‖ ^ 2 else 0

theorem Prefix.badMass_bounds (A : Setup q N n) (δ : ℚ) :
    0 ≤ P.badMass encode ψ H A δ ∧ P.badMass encode ψ H A δ ≤ ‖ψ‖ ^ 2 := by
  unfold Prefix.badMass
  constructor
  · exact sum_nonneg fun _ _ => by split <;> positivity
  · rw [← P.branch_total encode ψ H]
    exact sum_le_sum fun _ _ => by
      split
      · exact le_rfl
      · positivity

/-- The schedule may use the sampled setup throughout the prefix. Initial auxiliary state is
fixed before the sampling. The table reaches the prefix only through its coherent query gate.
Independent tapes or other oracle domains can be fixed when choosing `prefixFor`. -/
@[expose] noncomputable def badProbability (prefixFor : Setup q N n → Prefix q N w Z T)
    (encode : Key q N ↪ BitVec w) (ψ : Hybrid.Registers (Key q N) w Z) (δ : ℚ) : ℝ :=
  𝔼 A : Setup q N n, 𝔼 H : Table q N, (prefixFor A).badMass encode ψ H A δ

/-- The two-key bound to prove for a shared uniform MR19 table. The integer inequality encodes
`N ≥ (n + 1) log₂ q + 6λ`. The query cap applies for every setup value. -/
@[expose] def TwoKeyBound (q N n security Q₁ : ℕ) [Fact q.Prime] : Prop :=
  q ^ (n + 1) * 2 ^ (6 * security) ≤ 2 ^ N →
  ∀ {w : ℕ} {Z T : Type} [Fintype Z] [Fintype T]
    (encode : Key q N ↪ BitVec w) (ψ : Hybrid.Registers (Key q N) w Z)
    (prefixFor : Setup q N n → Prefix q N w Z T),
    ‖ψ‖ = 1 → (∀ A, MeasuredQueries.queries (prefixFor A).schedule ≤ Q₁) →
    badProbability prefixFor encode ψ ((2 : ℚ) ^ security)⁻¹ ≤
      (2 * (Q₁ : ℝ) + 1) ^ 4 / 2 ^ (2 * security + 1)

end EchoOT.ReceiverPrefix
