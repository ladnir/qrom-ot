import QromOT.Grouped.EightIdealTrial
import QromOT.Grouped.EightCorrection

/-! # The eight-way correction at a fixed packet -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
open Cslib.Probability Cslib.Probability.PMF Protocol Encoding.Checkpoint FS.Growing.Matrix
open scoped Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000

structure OutputSpec (S : Suite) (d : ℕ) where
  idx : (Fin S.n ⊕ Fin d) ≃ S.G × Index
  family : OutputFamily S.n d (Bits S.n)
  apply : ∀ u j (x : Rows S.G), S.π (mix (S.B u j) x) =
    family.map u (S.π ∘ x ∘ idx) j

variable {S : Suite} {d : ℕ} (M : OutputSpec S d) (T : S.Book) (k : S.KeysMsg)
  (P : S.ReplyMsg) (K : Secrets S) (σ : Bits S.n)

include M in
theorem OutputSpec.size : Fintype.card (Branches S) = 2^(S.n+d) := by
  have h := Fintype.card_congr M.idx
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod] at h
  rw [show Fintype.card (Branches S) = 8 ^ Fintype.card S.G by
         unfold Branches; rw [Fintype.card_fun]; congr 1]
  rw [h,mul_comm _ 3,pow_mul]
  rfl

def badPacket (T : S.Book) (K : Secrets S) (k : S.KeysMsg) (L : Body S.G) :=
  (∃ i, ¬Function.Injective (effective T k (L,0) K i)) ∨
  ¬Separates S.π (cols T k (L,0)) (tags T k (L,0)) (selected (effective T k (L,0) K))

theorem safe (h : ¬badPacket T K k P.1) :
    (∀ i, Function.Injective (effective T k P K i)) ∧
    Separates S.π (cols T k P) (tags T k P) (selected (effective T k P K)) :=
  ⟨fun i => by_contra fun hi => h (Or.inl ⟨i,hi⟩),by_contra fun he => h (Or.inr he)⟩

abbrev Passing := ↥(accepted T k P K)

def rb (u : Bits S.n) (b : Branches S) : S.TapeR := (tape k 0 K b (u,0)).r

def third (u : Bits S.n) (b : Branches S) :=
  correct (rb k K u b) S.π S.B σ (selected (effective T k P K) b)

def realThird [Nonempty (Passing T k P K)] :=
  (𝒰 (Bits S.n)).bind fun u => (𝒰 (Passing T k P K)).map fun b =>
    third T k P K σ u b.val

abbrev tiny (S : Suite) := 20 ^ Fintype.card S.G
def fewLoss (S : Suite) : ℝ := Real.sqrt (tiny S) / Fintype.card (Branches S)

include M in
theorem message_bound (h : ¬badPacket T K k P.1) [Nonempty (Passing T k P K)]
    (hl : tiny S < (accepted T k P K).card ^ 2) :
    ((accepted T k P K).card : ℝ) / Fintype.card (Branches S) *
      dist (realThird T k P K σ) (𝒰 (Correction S.n)) ≤ Walsh.correctionLoss Index d := by
  obtain ⟨hc,hs⟩ := safe T k P K h
  have hn : Nonempty ↥(passing S.π (cols T k P) (tags T k P) P.2 (effective T k P K)) :=
    inferInstanceAs (Nonempty (Passing T k P K))
  have hl' : ((Fintype.card Digit + 1)^2 / 4)^Fintype.card S.G < (accepted T k P K).card ^ 2 := by
    rw [show Fintype.card Digit = 8 by decide]
    exact hl
  refine le_trans (le_of_eq ?_) (Walsh.passing_bound (T := P.2)
    M.idx M.family hc hs (OutputSpec.size M) hl' σ)
  have hu : 𝒰 (Correction S.n) = (𝒰 (Bits S.n)).bind fun u =>
      (𝒰 (Bits S.n)).map (u,·) := by
    simpa only [PMF.map,Function.comp_def,PMF.bind_pure] using
      (QromOT.BatchOTq.uniform_prod_bind (α := Bits S.n) (β := Bits S.n) PMF.pure)
  rw [hu]
  refine congrArg (fun p => _ * dist p ((𝒰 (Bits S.n)).bind fun u => (𝒰 (Bits S.n)).map (u,·))) ?_
  unfold realThird
  refine congrArg _ (funext fun u => ?_)
  rw [PMF.map_comp]
  refine congrArg (fun f => (𝒰 (Passing T k P K)).map f) (funext fun b => ?_)
  exact Prod.ext rfl (funext fun j => congrArg (σ j + ·) (M.apply u j _))

end QromOT.BatchOT.Grouped.Eight.Suite.SenderGame
