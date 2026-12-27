module

public import QromOT.Grouped.MaskBridge
public import QromOT.Grouped.FreshExperiment

/-!
# The receiver's salted mask comparison

A first-message outcome determines how to split a salt slice into shared
data and discarded pad tables. Thus the retained branch may be chosen
*after* the coherent prefix. Both endpoints use one unchanged table. The
proof temporarily refreshes the salt slice, detaches the discarded pad
reads and translates the masks, then reverses the two comparisons.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.SaltedMasks
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Probability.PMF
open MaskBridge PadSwap GroupLaw Finset
open scoped BigOperators Classical Cslib.Probability.PMF

/-- Data available at the end of the prefix, with one independent tape
per group. The retained tables belong to D, alongside the shared offset.
The caller has access to those tables, the hints and retained seeds.
The remaining tables are accessible only via coherent queries. -/
structure Stage (G A U I L K D X C Y W : Type) (a b : ℕ) where
  order : G → A ≃ Option U
  split : Y ≃ D × (G × U → K → I → L)
  sample : D → G → C → X × (U → K)
  decode : Word a → Option ((G × U) × K)
  encode : G × U → K → (I → L) → Word b
  fixed : View D G X → G → I → L
  zeroMask : View D G X → G → I → L
  difference : View D G X → L
  tweak : View D G X → L
  test : View D G X → Test G A I L a b W

variable {G A U I L K D X C Y W R : Type} {a b : ℕ}
  [Zero A] [AddCommGroup L] [Module (ZMod 2) L]
  (bits : A → I → ZMod 2) (π : L →ₗ[ZMod 2] ZMod 2)
  (s : Stage G A U I L K D X C Y W a b)

variable [Fintype G] [Fintype I] [Wires W]

def Stage.program (sim : Bool) :=
  side bits s.order π s.fixed s.zeroMask s.difference s.tweak s.test
    (if sim then s.tweak else s.difference)

/-- Build the packet on the supplied salt slice and the sender's coins.
Both the direct pad reads and the subsequent oracle calls use that slice. -/
def Stage.respond (sim : Bool) (y : Y) (r : G → C) : SaltQuery.Closed W Bool :=
  let t := s.split y
  let z := fun i => s.sample t.1 i (r i)
  let seeds := fun j : G × U => (z j.1).2 j.2
  let x := (t.1,fun i => (z i).1)
  SaltQuery.initial s.decode s.encode t.2
    (s.program bits π sim x (FreshPad.read seeds t.2))

variable [Fintype U] [Fintype L] [Fintype K] [Nonempty K] [Fintype D] [Nonempty D]
  [Fintype X] [Fintype C] [Fintype Y] [Fintype R] [DecidableEq R]
  (coins : G → PMF C)

def Stage.law (t : D) (i : G) := (coins i).map (s.sample t i)

def Stage.cost (q : ℕ) : ℝ :=
  2 * ((∑ i : G, ∑ u : U, average (uniformOfFintype D) (fun t => error (s.law coins t i) u)) +
    q * 2 / √(Fintype.card K))

omit [Nonempty K] in
theorem Stage.actual_eq (sim : Bool) (ρ : Init W R) :
    (𝔼 y, average (pi (α := fun _ : G => C) coins)
      (fun r => SaltQuery.score ρ (s.respond bits π sim y r))) =
      actual s.decode s.encode (uniformOfFintype D) (s.law coins)
        (fun _ => ρ) (s.program bits π sim) := by
  let F := fun (d : D) (T : G × U → K → I → L) (r : G → C) =>
    let z := fun i => s.sample d i (r i)
    let v := FreshPad.read (fun j : G × U => (z j.1).2 j.2) T
    (run s.decode s.encode ρ T (s.program bits π sim (d, fun i => (z i).1) v) true).toReal
  let law := pi (α := fun _ : G => C) coins
  calc
    _ = 𝔼 z : D × (G × U → K → I → L), average law (F z.1 z.2) :=
      Fintype.expect_equiv s.split _ _ (fun _ => rfl)
    _ = 𝔼 d, average law (fun r => 𝔼 T, F d T r) := by
      rw [QromOT.BatchOTq.expect_prod]
      refine expect_congr rfl fun d _ => ?_
      simpa only [average_uniform] using average_comm
        (uniformOfFintype (G × U → K → I → L)) law (F d)
    _ = _ := by
      have pe (t : D) : pi (α := fun _ : G => X × (U → K)) (s.law coins t) =
          law.map (fun r i => s.sample t i (r i)) :=
        pi_map (α := fun _ : G => C) (β := fun _ => X × (U → K)) coins (s.sample t)
      simp only [actual, batch, collect, pe, MarginalCoupling.reveal, average_map,
        average_bind, average_uniform,
        QromOT.BatchOTq.expect_prod, expect_const univ_nonempty]
      rfl

theorem Stage.bound (hz : bits 0 = 0)
    (ho : ∀ x, π (s.difference x + s.tweak x) = 1)
    {q : ℕ} (hq : ∀ x m l, OracleComp.IsCostBounded
      (portCost (fun _ : Query a b => 1)) (s.test x m l) q) (ρ : Init W R) :
    |(𝔼 y, average (pi (α := fun _ : G => C) coins)
        (fun r => SaltQuery.score ρ (s.respond bits π false y r))) -
      (𝔼 y, average (pi (α := fun _ : G => C) coins)
        (fun r => SaltQuery.score ρ (s.respond bits π true y r)))| ≤ s.cost coins q := by
  rw [s.actual_eq, s.actual_eq]
  exact switch_difference bits s.order π hz s.decode s.encode (uniformOfFintype D)
    (s.law coins) (fun _ => ρ) s.fixed s.zeroMask s.difference s.tweak ho s.test hq


variable {N B Ω : Type} [Fintype N] [DecidableEq N] [Nonempty N]
  [Nonempty Y] [Fintype Ω]
  (blank : Y) (stage : N → (N → Y) → Ω → Stage G A U I L K D X C Y W a b)

def post (sim : Bool) : FreshExperiment.Post N Y (G → C) Ω W :=
  fun n T r ω =>
    (stage n (Function.update T n blank) ω).respond bits π sim (T n) r

/-- Bound both ends on unmodified tables. The retained branch is selected
by the stage after the prefix. Its choice cannot depend on the fresh slice.
The distribution charging the error is the actual first-message law. -/
theorem comparison (hz : bits 0 = 0)
    (decode : Word a → Option (N × B)) (enc : N → B → Y → Word b)
    (ρ : Init W R) (pre : Prog a b W Ω)
    (ho : ∀ n T ω x, let s := stage n T ω
      π (s.difference x + s.tweak x) = 1)
    {qp qs : ℕ}
    (hp : OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) pre qp)
    (hs : ∀ n T ω x m l, OracleComp.IsCostBounded
      (portCost (fun _ : Query a b => 1)) ((stage n T ω).test x m l) qs) :
    let run := FreshExperiment.game ρ decode enc pre (pi (α := fun _ : G => C) coins)
    |run (post bits π blank stage false) - run (post bits π blank stage true)| ≤
      (𝔼 n, 𝔼 T, average ((FreshExperiment.endState ρ
        (FreshSalt.before decode enc T pre)).map Prod.fst)
          (fun ω => (stage n (Function.update T n blank) ω).cost coins qs)) +
        2 * (qp * 2 / √(Fintype.card N)) := by
  intro run
  apply FreshExperiment.compare _ _ _ _ _ _ _ hp
  · intro n T i
    exact (abs_nonneg _).trans ((stage n (Function.update T n blank) i).bound
      bits π coins hz (ho _ _ _) (hs _ _ _) ρ)
  · intro n T i r
    simp only [post, Function.update_idem, Function.update_self]
    exact (stage n (Function.update T n blank) i).bound bits π coins hz (ho _ _ _) (hs _ _ _) r

end QromOT.BatchOT.Grouped.SaltedMasks
