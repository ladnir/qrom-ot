module

public import EchoOT.NativeReplayTimeline
public import EchoOT.NativeOracleSchedule
public import EchoOT.ReceiverBound

/-! A measured first flight of a native read-only execution retains its exact
weight when both oracle domains are presented to the two-key search bound. -/

public section
namespace EchoOT.PackedNativePrefix
open NativeReplayTimeline NativeReplayFlatten NativeOracleSchedule ReceiverPrefix Finset
open scoped BigOperators Classical

variable {K Q V Pad : ℕ → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, Nonempty (K i)] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (D : ProofDomains.Family K Q V Pad) (i : ℕ) {Z X B : Type}
  [Fintype Z] [Fintype X] (idle : X)
  (physical : D.oracle.Address i) (logical : K i) (budget : ℕ)
  (s : Script (D.oracle.Address i) Z X (D i).answerWidth B)
  (v : Hybrid.Registers (D.oracle.Address i) (D i).answerWidth Z) (unit : ‖v‖ = 1)

noncomputable def toPrefix : ProofInterface.Prefix (K i) (Q i) (V i)
    (DomainQuery.Logical (D.oracle.Address i) (Work (D.oracle.Address i) Z (D i).answerWidth) (D i).answerWidth)
    (History X budget) (D i).answerWidth where
  mr := mr D i
  proof := proof D i
  schedule := DomainQuery.lower (.inl logical) (address D i) (fun _ => 0)
    (s.schedule idle physical budget)
  state := DomainQuery.attach (.inl logical) (DomainQuery.scale (D i).answerWidth)
    (DomainQuery.attach physical (DomainQuery.scale (D i).answerWidth) v)
  normalized := by rw [DomainQuery.norm_attach, DomainQuery.norm_attach, unit]

theorem queries : MeasuredQueries.queries (toPrefix D i idle physical logical budget s v unit).schedule = budget := by
  rw [toPrefix, DomainQuery.queries_lower, Script.schedule_queries]

theorem weight (H : D.oracle.Table i) (covers : s.within budget) (score : B → ℝ) :
    s.evaluate (native D i H) (fun b u => score b * ‖u‖ ^ 2) v =
      ∑ h : History X budget, (((state (Script.control idle) s h).result.map score).getD 0) *
        ‖(toPrefix D i idle physical logical budget s v unit).branch (D.tables i H) h‖ ^ 2 := by
  rw [Script.schedule_weight idle _ s physical budget covers]
  apply sum_congr rfl
  intro h _
  simp only [toPrefix, ProofInterface.Prefix.branch, branch_domains, DomainQuery.norm_attach]

section Receiver
variable {q N : ℕ → ℕ} [∀ j, Fact (q j).Prime] {d : ℕ}
variable (L : ProofDomains.Family (fun j => Key (q j) (N j)) Q V Pad)
  (a : L.oracle.Address i) (k : Key (q i) (N i))
  (program : Setup (q i) (N i) d → Script (L.oracle.Address i) Z X (L i).answerWidth B)
  (initial : Setup (q i) (N i) d → Hybrid.Registers (L.oracle.Address i) (L i).answerWidth Z)
  (normalized : ∀ A, ‖initial A‖ = 1) (flight : Setup (q i) (N i) d → B → FirstFlight (q i) (N i))

noncomputable def first (A : Setup (q i) (N i) d) (h : History X budget) : FirstFlight (q i) (N i) :=
  (state (Script.control idle) (program A) h).result.bind (flight A)

theorem bad_weight (A : Setup (q i) (N i) d) (H : L.oracle.Table i)
    (covers : (program A).within budget) (δ : ℚ) :
    (program A).evaluate (native L i H)
        (fun b u => (if badFlight A (L.tables i H).1 δ (flight A b) then (1:ℝ) else 0) * ‖u‖ ^ 2)
        (initial A) =
      ReceiverSwitch.badMass (toPrefix L i idle a k budget (program A) (initial A) (normalized A))
        (first i idle budget L program flight A) A (L.tables i H) δ := by
  rw [weight L i idle a k budget (program A) (initial A) (normalized A) H covers]
  apply sum_congr rfl
  intro h _
  unfold first
  cases e : (state (Script.control idle) (program A) h).result with
  | none => simp
  | some b => by_cases ok : badFlight A (L.tables i H).1 δ (flight A b) <;> simp [ok]

local instance tableValues (x : L.oracle.Address i) : Fintype (L.oracle.Value i x) :=
  L.oracle.finite i x

include idle a k normalized in
/-- The average ranges over the actual uniform setup and padded native table.
The script and its normalized advice are selected before that table is drawn. -/
theorem two_exceptional (security : ℕ)
    (dimension : q i ^ (d + 1) * 2 ^ (6 * security) ≤ 2 ^ N i)
    (covers : ∀ A, (program A).within budget) :
    (𝔼 A : Setup (q i) (N i) d, 𝔼 H : L.oracle.Table i,
      (program A).evaluate (native L i H) (fun b u =>
        (if badFlight A (L.tables i H).1 ((2 : ℚ) ^ security)⁻¹ (flight A b) then (1 : ℝ) else 0) *
          ‖u‖ ^ 2) (initial A)) ≤
      (2 * (budget : ℝ) + 1) ^ 4 / 2 ^ (4 * security + 2) := by
  let pre A := toPrefix L i idle a k budget (program A) (initial A) (normalized A)
  let packet := first i idle budget L program flight
  let δ := ((2 : ℚ) ^ security)⁻¹
  have per (A : Setup (q i) (N i) d) :
      (𝔼 H : L.oracle.Table i, (program A).evaluate (native L i H) (fun b u =>
        (if badFlight A (L.tables i H).1 δ (flight A b) then (1 : ℝ) else 0) * ‖u‖ ^ 2) (initial A)) =
      𝔼 H : ProofInterface.Tables _ _ _, ReceiverSwitch.badMass (pre A) (packet A) A H δ := by
    apply Fintype.expect_equiv (L.tables i) _ _
    intro H
    exact bad_weight i idle budget L a k program initial normalized flight A H (covers A) δ
  change (𝔼 A, 𝔼 H : L.oracle.Table i, (program A).evaluate (native L i H) (fun b u =>
    (if badFlight A (L.tables i H).1 δ (flight A b) then (1 : ℝ) else 0) * ‖u‖ ^ 2) (initial A)) ≤ _
  simp_rw [per]
  have bound := ReceiverBound.jointBad_of_density pre packet δ budget
    (KeyDensity.mean_badDensity_le_sq security dimension)
    (fun A => (queries L i idle a k budget (program A) (initial A) (normalized A)).le)
  simpa only [ReceiverSwitch.jointBadProbability, mul_one_div] using bound

end Receiver
end EchoOT.PackedNativePrefix
