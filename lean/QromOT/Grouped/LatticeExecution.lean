import QromOT.Grouped.LatticeGlobal
import QromOT.Grouped.LatticeResidual

/-! # Asymptotic consequence of Gaussian decision LWE

The sole efficiency premise below concerns implementations of the actual
reduction tests on CSLib's word interface. It is separate from the polynomial
bound on the number of joint public queries. The conclusion is closeness of
executions. It does not certify simulator runtime or a composition theorem.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice
open Cslib Cslib.Crypto QromOT.BatchOTq
open FS.Growing FS.Growing.Regev
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

open Shape Shape.Encoding Cslib.Quantum Cslib.Crypto.Protocols.UC
  Cslib.Crypto.Protocols.UC.Quantum Filter

theorem residual_small (C : ℕ → Finset (Fin 2)) {q : ℕ → ℕ} (hq : PolynomiallyBounded q) :
    Small (fun k => residual k (C k) (q k) (cutoff k)) := by
  refine negligible_of_le (Negligible.max (honest_small hq)
    (Negligible.max (sender_small hq) (receiver_small hq))) fun k => ?_
  dsimp only [residual]
  split
  · exact le_max_left _ _
  · split
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · split
      · exact (le_max_right _ _).trans (le_max_right _ _)
      · simp

abbrev TestList := ∀ k, List (Switch.Test (shape k))

/-- Dummy slots are constant tests. There are three slots even if the
corruption set changes with the security parameter. -/
def slotTest (L : TestList) (i k : ℕ) : Switch.Test (shape k) :=
  (L k)[i]?.getD (fun _ => PMF.pure false)

def TestTime (L : TestList) : Prop :=
  ∀ i : Fin 3, Implemented (fun k =>
    wordTest k (slotTest L i k) (context k (slotTest L i k)))

private theorem first_three {X : Type} (d : X) (f : X → ℝ) (l : List X)
    (hn : l.length ≤ 3) (h : 0 ≤ f d) :
    (l.map f).sum ≤ (f (l[0]?.getD d) + f (l[1]?.getD d)) + f (l[2]?.getD d) := by
  match l with
  | [] => simp; linarith
  | [x] => simp; linarith
  | [x,y] => simp; linarith
  | [x,y,z] => simp [add_assoc]
  | _ :: _ :: _ :: _ :: _ => simp at hn; omega

theorem tests_small (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise)
    (L : TestList) (hn : ∀ k, (L k).length ≤ 3) (ht : TestTime L) :
    Small (fun k => ((L k).map (charge k)).sum) := by
  have h (i : Fin 3) : Small (fun k => charge k (slotTest L i k)) :=
    charge_negligible hard (slotTest L i) (ht i)
  exact ((Small.add (h 0) (h 1)).add (h 2)).mono fun k =>
    first_three (fun _ => PMF.pure false) (charge k) (L k) (hn k) (by unfold charge; positivity)

variable {Sid AQ AR : Type} [DecidableEq Sid] [Fintype Sid] {LA : ℕ → AQ → Type}
  (E : ∀ k, (shape k).Encoding Sid) (sid : ℕ → Sid)
  (A : ∀ k, (E k).RealAdv (sid k) AQ AR LA)
  (C : ℕ → Finset (Fin 2)) (Z : ∀ k, (E k).Caller (sid k) (C k) AQ AR LA)
  (z : ℕ → List Bool)

def actualTests : TestList := fun k =>
  let ctx := Global.AuthenticatedAbsorb.joint (A k) (C k) (Z k)
  keyTests k (E k) (sid k) (ctx k (z k)) (ctx.init k (z k)) (C k)

theorem at_most_three (k : ℕ) : (actualTests E sid A C Z z k).length ≤ 3 := by
  unfold actualTests keyTests
  dsimp only
  split
  · simp
  · split
    · exact (senderTests_length _ _ _ _ _).le
    · simp

/-- For every real adversary the same explicit simulator works against
all environments satisfying the two stated resource obligations. -/
theorem gaussian_execution
    (hard : QuantumAdviceDecisionLWE n samples width gaussianNoise) :
    ∃ sim : ∀ k, (E k).IdealAdv (sid k) AQ AR LA,
      (∀ k, sim k = (E k).simulator (sid k) (enc k) (key k) (A k)) ∧
      ∀ (C : ℕ → Finset (Fin 2)) (Z : ∀ k, (E k).Caller (sid k) (C k) AQ AR LA)
        (z : ℕ → List Bool) (q : ℕ → ℕ), PolynomiallyBounded q →
        (∀ k, OracleComp.IsCostBounded ((E k).count _)
          (Global.AuthenticatedAbsorb.joint (A k) (C k) (Z k) k (z k)) (q k)) →
        TestTime (actualTests E sid A C Z z) →
        Negligible (fun k =>
          |(Quantum.GlobalPort.exec (E k).setup ((E k).real (sid k) (enc k) (key k))
              (A k) (C k) (Z k) k (z k) true).toReal -
           (Quantum.GlobalPort.exec (E k).setup ((E k).ideal (sid k))
              (sim k) (C k) (Z k) k (z k) true).toReal|.toNNReal) := by
  refine ⟨fun k => (E k).simulator (sid k) (enc k) (key k) (A k), fun _ => rfl, ?_⟩
  intro C Z z q hq hb ht
  have h := (tests_small hard _ (at_most_three E sid A C Z z) ht).add (residual_small C hq)
  refine negligible_of_eventually_le h ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  obtain ⟨_,rfl,hs⟩ := gaussian_reduction k (E k) (sid k) hk (A k)
  exact Real.toNNReal_mono (hs (C k) (Z k) k (z k) (q k) (cutoff k) (positive k) (hb k))

end QromOT.BatchOT.Grouped.Lattice
