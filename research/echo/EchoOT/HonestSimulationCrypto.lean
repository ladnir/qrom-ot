module

public import EchoOT.ReceiverSwitch
public import EchoOT.SenderLWE
public import EchoOT.KeyDensityMoment
import all EchoOT.SenderProgramming

/-!
# Transcript replacements with two honest parties

The honest receiver's first choice is measured before generating its first packet.
A decisional LWE sample can then supply the receiver's normal key. In the uniform
case both labels are independent uniform addresses, with the original table intact.
-/

public section

namespace EchoOT.HonestSimulation

open Cslib.Probability (CloseTo closeTo_of_dist_le_ofReal closeTo_ofReal_iff_dist_le)
open Cslib.Probability.PMF Finset
open ReceiverPrefix (Key Setup Table Hiding reconstructedKeys)
open ProofInterface (Prefix Tables Workspace average)
open SenderLWE (Challenge Tape)
open scoped BigOperators Classical NNReal

section FirstFlight

variable {K : Type} [AddCommGroup K]

@[expose] def addressesFrom (H : K → K) (b : Bool) (p a : K) : Real.Branches K :=
  SenderLWE.label b (p - H a) a

def addressesEquiv (H : K → K) (b : Bool) : (K × K) ≃ Real.Branches K where
  toFun pa := addressesFrom H b pa.1 pa.2
  invFun t := (t b + H (t (!b)), t (!b))
  left_inv pa := by simp [addressesFrom]
  right_inv t := by
    funext j
    cases b <;> cases j <;> simp [addressesFrom, SenderLWE.label]

variable [Fintype K]

theorem uniform_addresses (H : K → K) (b : Bool) (score : Real.Branches K → ℝ) :
    (𝔼 p : K, 𝔼 a : K, score (addressesFrom H b p a)) = 𝔼 t, score t := by
  calc
    _ = 𝔼 pa ∈ (univ : Finset K) ×ˢ (univ : Finset K), score (addressesFrom H b pa.1 pa.2) :=
      (expect_product univ univ (fun pa : K × K => score (addressesFrom H b pa.1 pa.2))).symm
    _ = _ := by
      rw [univ_product_univ]
      exact Fintype.expect_equiv (addressesEquiv H b) _ _ (fun _ => rfl)

variable [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
theorem tied_iff (H : K → K) (b : Bool) (p a : K) :
    addressesFrom H b p a false = addressesFrom H b p a true ↔ p - H a = a := by
  cases b <;> simp [addressesFrom, SenderLWE.label, eq_comm]

/-- A first-flight tie is the same event for either choice. The environment
may choose later or withhold the command after coherent oracle queries. -/
theorem collision_density (p a : K) (b : Bool) :
    (𝔼 H : K → K, if addressesFrom H b p a false = addressesFrom H b p a true then (1 : ℝ) else 0) =
      (Fintype.card K : ℝ)⁻¹ := by
  simp only [tied_iff, SenderProgramming.collision_density]

end FirstFlight

section Reduction

variable {q N n w : ℕ} [Fact q.Prime] {Q V Z M : Type}
variable [Fintype Q] [Fintype V] [Fintype Z] [Fintype M]

/-- A measured prefix can query the original joint oracle, retain its state, and
choose whether to issue the first receiver input. The continuation receives the
same table, measured residual and concrete first-flight pair, including ties. -/
structure FlightTest (q N n w : ℕ) (Q V Z M : Type) [Fact q.Prime]
    [Fintype Q] [Fintype Z] [Fintype M] where
  pre : Setup q N n → Prefix (Key q N) Q V Z M w
  choose : Setup q N n → M → Option Bool
  score : Setup q N n → Tables (Key q N) Q V → M → Option (Real.Branches (Key q N)) →
    Workspace (Key q N) Q Z w → ℝ

namespace FlightTest

variable (F : FlightTest q N n w Q V Z M)

@[expose] noncomputable def reduction (c : Challenge q N n) : ℝ :=
  let (A,p) := c
  𝔼 H : Tables (Key q N) Q V, ∑ m,
    𝔼 a : Key q N, F.score A H m ((F.choose A m).map (fun b => addressesFrom H.1 b p a))
      ((F.pre A).branch H m)

@[expose] noncomputable def normal (noise : PMF (ZMod q)) : ℝ :=
  𝔼 A : Setup q N n, average (SenderLWE.tapeLaw noise) fun tape =>
    𝔼 H : Tables (Key q N) Q V, ∑ m,
      𝔼 a : Key q N, F.score A H m
        ((F.choose A m).map (fun b => addressesFrom H.1 b (SenderLWE.normalKey A tape) a))
        ((F.pre A).branch H m)

@[expose] noncomputable def uniform : ℝ :=
  𝔼 A : Setup q N n, 𝔼 H : Tables (Key q N) Q V, 𝔼 t : Real.Branches (Key q N), ∑ m,
    F.score A H m ((F.choose A m).map (fun _ => t)) ((F.pre A).branch H m)

theorem normal_eq (noise : PMF (ZMod q)) :
    average (SenderLWE.normalChallenge noise) F.reduction = F.normal noise := by
  rw [SenderLWE.normalChallenge, AdaptiveProof.average_bind, AdaptiveProof.average_uniform]
  simp only [AdaptiveProof.average_map, normal, reduction]

theorem uniform_eq :
    average SenderLWE.uniformChallenge F.reduction = F.uniform := by
  rw [SenderLWE.uniformChallenge, AdaptiveProof.average_bind, AdaptiveProof.average_uniform]
  simp only [AdaptiveProof.average_map, AdaptiveProof.average_uniform, uniform, reduction]
  apply expect_congr rfl
  intro A _
  rw [expect_comm]
  apply expect_congr rfl
  intro H _
  rw [expect_sum_comm, expect_sum_comm]
  apply sum_congr rfl
  intro m _
  cases chosen : F.choose A m with
  | none => simp
  | some b =>
    simpa only [chosen, Option.map_some] using
      uniform_addresses H.1 b (fun t => F.score A H m (some t) ((F.pre A).branch H m))

theorem lwe_gap (noise : PMF (ZMod q)) :
    |F.normal noise - F.uniform| = SenderLWE.advantage noise F.reduction := by
  rw [SenderLWE.advantage, normal_eq, uniform_eq]

end FlightTest
end Reduction

section Payload

variable {q N n ℓ g : ℕ} [Fact q.Prime]

open ReceiverSwitch (Bits Cipher Coins encryptLaw)

@[expose] noncomputable def honestPayloadLaw (A : Setup q N n) (D : ZMod q)
    (p : Real.Branches (Key q N)) (msg : Real.Branches (Bits ℓ)) :
    PMF (Real.Branches (Cipher q n ℓ g)) :=
  pi fun b => encryptLaw A D (p b) g (msg b)

theorem honestPayloadLaw_eq (A : Setup q N n) (D : ZMod q)
    (p : Real.Branches (Key q N)) (msg : Real.Branches (Bits ℓ)) :
    honestPayloadLaw (g := g) A D p msg =
      (uniformOfFintype (Real.Branches (Coins N ℓ g))).map
        (fun Y b => PackedRegev.encrypt A D (p b) g (msg b) (Y b)) := by
  simpa only [ReceiverSwitch.pairLaw, Bool.false_and, Bool.false_eq_true, ite_false, honestPayloadLaw] using
    ReceiverSwitch.pairLaw_unmasked A D p g false msg

/-- Both payload ciphertexts can be replaced simultaneously. The bound is
uniform in the two first offers, so the offers may arrive after an arbitrary
interaction with the first three flights. -/
theorem honestPayloadLaw_close (A : Setup q N n) (D : ZMod q)
    (p : Real.Branches (Key q N)) (msg : Real.Branches (Bits ℓ))
    {δ : ℚ} (hδ : 0 ≤ δ) (hide : ∀ b, Hiding A (p b) δ) :
    CloseTo (honestPayloadLaw (g := g) A D p msg)
      (uniformOfFintype (Real.Branches (Cipher q n ℓ g)))
      (ENNReal.ofReal (2 * (PackedRegev.Columns ℓ g : ℝ) * (δ : ℝ))) := by
  have δnonneg : 0 ≤ (δ : ℝ) := by exact_mod_cast hδ
  have loss_nonneg : 0 ≤ (PackedRegev.Columns ℓ g : ℝ) * (δ : ℝ) := by positivity
  rw [honestPayloadLaw, ← pi_uniformOfFintype]
  apply closeTo_of_dist_le_ofReal
  refine (dist_pi_le_sum _ _).trans ?_
  calc
    _ ≤ ∑ _ : Bool, (PackedRegev.Columns ℓ g : ℝ) * (δ : ℝ) := by
      apply sum_le_sum
      intro b _
      exact (closeTo_ofReal_iff_dist_le loss_nonneg).mp
        (ReceiverSwitch.encryptLaw_close A D (p b) g (msg b) hδ (hide b))
    _ = 2 * (PackedRegev.Columns ℓ g : ℝ) * (δ : ℝ) := by
      simp only [Fintype.sum_bool]
      ring

open KeyDensity (badDensity)

theorem mean_key (t : Real.Branches (Key q N)) (b : Bool) (f : Key q N → ℝ) :
    (𝔼 H : Table q N, f (reconstructedKeys H t b)) = 𝔼 p, f p := by
  calc
    _ = 𝔼 k : Key q N, f (t b + k) := by
      simpa only [Fintype.expect_const, reconstructedKeys] using
        SenderProgramming.mean_lookup (t (!b)) (fun _ k => f (t b + k))
    _ = _ := Fintype.expect_equiv (Equiv.addLeft (t b)) _ _ (fun _ => rfl)

/-- Once the two labelled addresses are sampled uniformly before the prefix,
the bad-key charge can ignore whether the environment ever uses those addresses.
The two marginals are uniform even if the addresses are equal. -/
theorem mean_badKeys (A : Setup q N n) (t : Real.Branches (Key q N)) (δ : ℚ) :
    (𝔼 H : Table q N, if (∀ b, Hiding A (reconstructedKeys H t b) δ) then (0 : ℝ) else 1) ≤
      2 * badDensity A δ := by
  let fail (p : Key q N) := if ¬ Hiding A p δ then (1 : ℝ) else 0
  calc
    _ ≤ 𝔼 H : Table q N, (fail (reconstructedKeys H t false) + fail (reconstructedKeys H t true)) := by
      apply expect_le_expect
      intro H _
      have atBoth : (∀ b, Hiding A (reconstructedKeys H t b) δ) ↔
          Hiding A (reconstructedKeys H t false) δ ∧ Hiding A (reconstructedKeys H t true) δ :=
        ⟨fun all => ⟨all false, all true⟩, fun ⟨f,u⟩ b => by cases b <;> assumption⟩
      by_cases f : Hiding A (reconstructedKeys H t false) δ
      · by_cases u : Hiding A (reconstructedKeys H t true) δ
        · rw [ite_eq_left (atBoth.mpr ⟨f,u⟩)]
          simp [fail, f, u]
        · rw [ite_eq_right fun all => u (all true)]
          simp [fail, f, u]
      · rw [ite_eq_right fun all => f (all false)]
        by_cases u : Hiding A (reconstructedKeys H t true) δ <;> simp [fail, f, u]
    _ = _ := by
      rw [expect_add_distrib, mean_key, mean_key, ← two_mul]
      rfl

end Payload

end EchoOT.HonestSimulation
