import EchoOT.Compressed.AsymChannel39
import EchoOT.Compressed.AsymTensor39

/-! # Lifting a single subset-sum test to a complete ciphertext -/

noncomputable section
namespace EchoOT.BatchOT.FS.Growing38.Regev
open Finset
open Kernel (raw coin setup)
open Asym.Narrow.Overlay.Sender.Delivery (branchBit bitBranch)
open scoped BigOperators Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable (k : ℕ)

/-- Put the sibling tape on the outside of the expectation. -/
def oriented (b : ZMod 2) : Bits (ecSize k) ≃ Rand k × Rand k :=
  if b = 0 then (split k).trans (Equiv.prodComm _ _) else split k

def join (b : ZMod 2) (u v : Vec k (Obs k)) (r t : Tail k) : CT k :=
  if b = 0 then (assemble k v u,t,r) else (assemble k u v,r,t)

variable (A : Bits (aSize k)) (K : ZMod 2 → Bits (keySize k)) (l : ZMod 2 → Bits (label k))
  (b : ZMod 2)

def simulate (y : Rand k) (u : Vec k (Obs k)) (v : Vec k (Res k)) : CT k :=
  join k b (observe k A ∘ y) u
    (translated k (l (b+1)) (hash k (K (b+1)) ∘ y)) (translated k (l b) v)

theorem simulate_real (z : Bits (ecSize k)) :
    let p := oriented k b z
    simulate k A K l b p.1 (observe k A ∘ p.2) (hash k (K b) ∘ p.2) = ct k A z K l := by
  have h0 := translate_eq k z 0 (K 0) (l 0)
  have h1 := translate_eq k z 1 (K 1) (l 1)
  change translated k _ (hash k _ ∘ tape k z false) = _ at h0
  change translated k _ (hash k _ ∘ tape k z true) = _ at h1
  fin_cases b
  · change (assemble k (observe k A ∘ tape k z false) (observe k A ∘ tape k z true),
      translated k (l 0) (hash k (K 0) ∘ tape k z false),
      translated k (l 1) (hash k (K 1) ∘ tape k z true)) = _
    rw [assemble_eq,h0,h1]; rfl
  · change (assemble k (observe k A ∘ tape k z false) (observe k A ∘ tape k z true),
      translated k (l 0) (hash k (K 0) ∘ tape k z false),
      translated k (l 1) (hash k (K 1) ∘ tape k z true)) = _
    rw [assemble_eq,h0,h1]; rfl

theorem simulate_random (z : Bits (ecSize k)) (v : Vec k (Res k)) :
    let p := oriented k b z
    simulate k A K l b p.1 (observe k A ∘ p.2) v =
      replace k b (ct k A z K l) (translated k (l b) v) := by
  intro p
  rw [← simulate_real k A K l b z]
  fin_cases b <;> rfl

def single (e : ℝ) : Prop :=
  ∀ f : Obs k → Res k → ℝ, (∀ u v, 0 ≤ f u v) → (∀ u v, f u v ≤ 1) →
    |(𝔼 x : Sel k, f (observe k A x) (hash k (K b) x)) -
      (𝔼 x : Sel k, 𝔼 v : Res k, f (observe k A x) v)| ≤ e

theorem row_test (e : ℝ) (gap : single k A K b e) (f : CT k → ℝ)
    (lo : ∀ c, 0 ≤ f c) (hi : ∀ c, f c ≤ 1) :
    |(𝔼 z : Bits (ecSize k), f (ct k A z K l)) -
      (𝔼 z : Bits (ecSize k), 𝔼 v : Tail k, f (replace k b (ct k A z K l) v))| ≤ label k * e := by
  let F (y : Rand k) (u : Vec k (Obs k)) (v : Vec k (Res k)) := f (simulate k A K l b y u v)
  have real : (𝔼 z : Bits (ecSize k), f (ct k A z K l)) =
      𝔼 p : Rand k × Rand k, F p.1 (observe k A ∘ p.2) (hash k (K b) ∘ p.2) :=
    Fintype.expect_equiv (oriented k b) _ _ fun z =>
      congrArg f (simulate_real k A K l b z).symm
  have ideal : (𝔼 z : Bits (ecSize k), 𝔼 v : Tail k, f (replace k b (ct k A z K l) v)) =
      𝔼 p : Rand k × Rand k, 𝔼 v, F p.1 (observe k A ∘ p.2) v := by
    apply Fintype.expect_equiv (oriented k b)
    intro z
    symm
    exact Fintype.expect_equiv (translated k (l b)) _ _ fun v =>
      congrArg f (simulate_random k A K l b z v)
  rw [real,ideal,EchoOT.BatchOTq.expect_prod,EchoOT.BatchOTq.expect_prod]
  exact LHL.abs_avg_sub _ _ _ fun y =>
    LHL.tensor (observe k A) (hash k (K b)) e gap (label k) (F y)
      (fun _ _ => lo _) (fun _ _ => hi _)

end EchoOT.BatchOT.FS.Growing38.Regev
