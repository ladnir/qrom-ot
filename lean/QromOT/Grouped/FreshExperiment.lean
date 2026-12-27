module

public import QromOT.Grouped.FreshSalt
public import QromOT.Algebra.Average
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith

/-!
# Carrying a fresh-slice comparison through a coherent prefix

The prefix ends with a classical first message and a quantum state that
may be entangled with a reference. Charge the suffix error according to
the actual first-message distribution. Only the message type is finite.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.FreshExperiment
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Probability.PMF
open PadSwap SaltQuery Finset
open scoped BigOperators Classical ENNReal

variable {Ω S B : Type}

private theorem one_side (p : PMF S) (f g : S → PMF Bool) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ s, (f s true).toReal - (g s true).toReal ≤ c) :
    (p.bind f true).toReal - (p.bind g true).toReal ≤ c := by
  have e := bind_apply_le_add_const_on_support p (f := f) (g := g) true
    (c := ENNReal.ofReal c) (fun s _ => by
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (f s) true)]
      exact ENNReal.ofReal_le_of_le_toReal (by
        rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hc]
        linarith [h s]))
  have h' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩) e
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hc] at h'
  linarith

variable [Fintype Ω]

theorem pass (p : PMF (Ω × S)) (f g : Ω × S → PMF Bool) (ε : Ω → ℝ)
    (hc : ∀ i, 0 ≤ ε i)
    (h : ∀ i s, |(f (i,s) true).toReal - (g (i,s) true).toReal| ≤ ε i) :
    |(p.bind f true).toReal - (p.bind g true).toReal| ≤ average (p.map Prod.fst) ε := by
  have eq (k : Ω × S → PMF Bool) : p.bind k =
      (p.map Prod.fst).bind fun i => (conditionalSnd p i).bind fun s => k (i,s) := by
    conv => lhs; rw [← bind_conditionalSnd p]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  rw [eq f, eq g, bind_apply_toReal, bind_apply_toReal, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  rw [abs_sub_le_iff]
  exact ⟨one_side (conditionalSnd p i) (fun s => f (i,s)) (fun s => g (i,s))
    _ (hc i) (fun s => (abs_sub_le_iff.mp (h i s)).1),
    one_side (conditionalSnd p i) (fun s => g (i,s)) (fun s => f (i,s))
    _ (hc i) (fun s => (abs_sub_le_iff.mp (h i s)).2)⟩

variable {W R : Type} [Wires W] [Fintype R] [DecidableEq R]
  (ρ : Init W R)

def endState (P : Closed W Ω) : PMF (Ω × Init W R) :=
  ProbOracleComp.runWith (closedHandler (W ⊕ Empty)) P ρ

variable [Fintype B]

/-- Choose private randomness independently of the prefix. The same bound
must hold for every post-prefix quantum state. -/
theorem cut (P : Closed W Ω) (coins : PMF B) (f g : B → Ω → Closed W Bool)
    (ε : Ω → ℝ) (hc : ∀ i, 0 ≤ ε i)
    (h : ∀ i (s : Init W R),
      |average coins (fun r => score s (f r i)) -
        average coins (fun r => score s (g r i))| ≤ ε i) :
    |average coins (fun r => score ρ (P >>= f r)) -
      average coins (fun r => score ρ (P >>= g r))| ≤
      average ((endState ρ P).map Prod.fst) ε := by
  let k (F : B → Ω → Closed W Bool) (z : Ω × Init W R) (r : B) :=
    (ProbOracleComp.runWith (closedHandler (W ⊕ Empty)) (F r z.1) z.2).map Prod.fst
  have eq (F : B → Ω → Closed W Bool) :
      average coins (fun r => score ρ (P >>= F r)) =
        ((endState ρ P).bind (fun z => coins.bind (k F z)) true).toReal := by
    rw [PMF.bind_comm, bind_apply_toReal]
    simp only [average, score, ProbOracleComp.runWith_bind, PMF.map_bind, k, endState]
  rw [eq f, eq g]
  refine pass _ _ _ ε hc fun i s => ?_
  rw [bind_apply_toReal, bind_apply_toReal]
  exact h i s


variable {a b : ℕ} {N X Y : Type} [Fintype N] [DecidableEq N] [Nonempty N]
  [Fintype Y] [Nonempty Y]
  (decode : Word a → Option (N × X)) (enc : N → X → Y → Word b)
  (pre : Prog a b W Ω) (coins : PMF B)

abbrev Post (N Y B Ω W : Type) := N → (N → Y) → B → Ω → Closed W Bool

omit [Fintype Ω] in
theorem refresh (post : Post N Y B Ω W) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) pre Q) :
    |(𝔼 n, 𝔼 T, 𝔼 v, average coins (fun r => score ρ
        (FreshSalt.before decode enc T pre >>= post n (Function.update T n v) r))) -
      (𝔼 n, 𝔼 T, average coins (fun r => score ρ
        (FreshSalt.before decode enc T pre >>= post n T r)))| ≤
      Q * 2 / √(Fintype.card N) := by
  have he {Z : Type} [Fintype Z] [Nonempty Z] (f : Z → B → ℝ) :
      (𝔼 z, average coins (f z)) = average coins (fun r => 𝔼 z, f z r) := by
    simpa only [average_uniform] using average_comm (uniformOfFintype Z) coins f
  simp_rw [he]
  exact average_gap_le coins fun r => FreshSalt.refresh decode enc ρ pre
    (fun n T => post n T r) hq

def game (post : Post N Y B Ω W) : ℝ :=
  𝔼 n, 𝔼 T, average coins (fun r => score ρ (FreshSalt.before decode enc T pre >>= post n T r))

def fresh (post : Post N Y B Ω W) : ℝ :=
  𝔼 n, 𝔼 T, 𝔼 v, average coins (fun r => score ρ
    (FreshSalt.before decode enc T pre >>= post n (Function.update T n v) r))

/-- Lift a post-disclosure comparison back to the two executions on
unchanged tables. Salt search is charged on each side. -/
theorem compare (F H : Post N Y B Ω W) {Q : ℕ}
    (hq : OracleComp.IsCostBounded (portCost (fun _ : Query a b => 1)) pre Q)
    (ε : N → (N → Y) → Ω → ℝ) (hc : ∀ n T i, 0 ≤ ε n T i)
    (h : ∀ n T i (s : Init W R),
      |(𝔼 v, average coins (fun r => score s (F n (Function.update T n v) r i))) -
       (𝔼 v, average coins (fun r => score s (H n (Function.update T n v) r i)))| ≤ ε n T i) :
    |game ρ decode enc pre coins F - game ρ decode enc pre coins H| ≤
      (𝔼 n, 𝔼 T, average ((endState ρ (FreshSalt.before decode enc T pre)).map Prod.fst)
        (ε n T)) + 2 * (Q * 2 / √(Fintype.card N)) := by
  let P := FreshSalt.before (W := W) (Ω := Ω) decode enc
  let draw := (uniformOfFintype Y).bind fun v => coins.map (v, ·)
  have flat (f : Y × B → ℝ) :
      average draw f = 𝔼 v, average coins (fun r => f (v,r)) := by
    simp only [draw, average_bind, average_map, average_uniform]
  have localBound (n : N) (T : N → Y) :=
    cut ρ (P T pre) draw
      (fun z => F n (Function.update T n z.1) z.2)
      (fun z => H n (Function.update T n z.1) z.2) (ε n T) (hc n T)
      (fun i s => by simp only [flat]; exact h n T i s)
  simp only [flat] at localBound
  have mid : |fresh ρ decode enc pre coins F - fresh ρ decode enc pre coins H| ≤
      𝔼 n, 𝔼 T, average ((endState ρ (P T pre)).map Prod.fst) (ε n T) := by
    unfold fresh
    rw [← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le_expect fun n _ => ?_)
    rw [← expect_sub_distrib]
    exact (abs_expect_le _ _).trans (expect_le_expect fun T _ => localBound n T)
  have left := refresh ρ decode enc pre coins F hq
  have right := refresh ρ decode enc pre coins H hq
  let u := fresh ρ decode enc pre coins
  let v := game ρ decode enc pre coins
  have l : |v F - u F| ≤ Q * 2 / √(Fintype.card N) := (abs_sub_comm _ _).le.trans left
  have r : |u H - v H| ≤ Q * 2 / √(Fintype.card N) := right
  exact (abs_sub_le (v F) (u F) (v H)).trans
    ((add_le_add l ((abs_sub_le (u F) (u H) (v H)).trans (add_le_add mid r))).trans_eq (by ring))

end QromOT.BatchOT.Grouped.FreshExperiment
