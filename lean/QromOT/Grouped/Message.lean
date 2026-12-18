import QromOT.Grouped.WalshSource
import QromOT.Algebra.Sender.Proofs.StatBounds
import QromOT.Grouped.FSBank

/-! # The actual third message after the adaptive packet check -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape
open FS.Growing.Matrix Cslib.Probability Cslib.Probability.PMF
open scoped Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

/-- A structural property of the public output map, independent of the sender's packet. -/
structure OutputSpec (P : Params) (d : ℕ) where
  row : (Fin P.n ⊕ Fin d) ≃ P.Row
  family : OutputFamily P.n d P.OutSeed
  apply : ∀ u j w, dot (P.outRow u j) w = family.map u (w ∘ row) j

variable {P : Params} {S : Shape P} {d : ℕ} (M : OutputSpec P d)

/-- No choice of basis, dense matrix or sampling algorithm is required. -/
def OutputSpec.ofSound (D : P.Sound) : OutputSpec P D.s where
  row := D.rowSplit.symm
  family := D.output
  apply := CorruptSender.Proofs.dot_outRow D

def OutputSpec.idx (S : Shape P) := M.row.trans S.coord.symm

include M in
theorem OutputSpec.size (S : Shape P) :
    Fintype.card (S.G → S.A) = 2 ^ (P.n + d) := by
  have h := Fintype.card_congr (M.idx S)
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod] at h
  rw [Fintype.card_fun,Fintype.card_congr S.bits,Fintype.card_fun,ZMod.card,
    ← pow_mul,h,mul_comm (Fintype.card S.I)]

variable (T : S.Table) (k : S.First) (R : S.Response) (K : S.G → S.A → P.KeyCoins)

theorem safe (h : ¬badPacket T K k R.1) :
    (∀ i, Function.Injective (effective T (T ⟨.first,k⟩) R K i)) ∧
    Separates P.π (columns T (T ⟨.first,k⟩) R) (verifier T (T ⟨.first,k⟩) R)
      (selected (effective T (T ⟨.first,k⟩) R K)) :=
  ⟨fun i => by_contra fun hi => h (Or.inl ⟨i,hi⟩), by_contra fun he => h (Or.inr he)⟩

variable (r : S.Receiver) (σ : P.Choice)

def third (digest : Dig P) (u : P.OutSeed) (b : S.G → S.A) : Correction P :=
  let rb := { branch K r b with matrix := u }
  correct rb σ (labels T rb (packetChallenge T digest R) R.1)

theorem third_eq (digest : Dig P) (u : P.OutSeed) (b : S.G → S.A) :
    third T R K r σ digest u b =
      (u, σ + M.family.map u (P.π ∘ selected (effective T digest R K) b ∘ M.idx S)) := by
  rw [effective_eq T digest R K r b]
  refine Prod.ext rfl ?_
  funext j
  let x := labels T (branch K r b) (packetChallenge T digest R) R.1
  have he : P.π ∘ (x ∘ S.coord) ∘ M.idx S = (P.π ∘ x) ∘ M.row := by
    funext i
    simp [OutputSpec.idx]
  change σ j + P.π (mix (P.outRow u j) x) =
    σ j + M.family.map u (P.π ∘ (x ∘ S.coord) ∘ M.idx S) j
  rw [he, ← M.apply]
  simp [mix,dot,map_sum]

variable [Nonempty P.OutSeed]

abbrev Passing (k : S.First) := ↥(accepted T (T ⟨.first,k⟩) R K)

def realThird [Nonempty (Passing T R K k)] :=
  (𝒰 P.OutSeed).bind fun u => (𝒰 (Passing T R K k)).map fun b =>
    third T R K r σ (T ⟨.first,k⟩) u b.val

def idealThird (P : Params) [Nonempty P.OutSeed] :=
  (𝒰 P.OutSeed).bind fun u => (𝒰 (Bits P.n)).map (u, ·)

set_option maxHeartbeats 650000 in
include M in
theorem message_bound (h : ¬badPacket T K k R.1) [Nonempty (Passing T R K k)]
    (hl : ((Fintype.card S.A + 1)^2 / 4)^Fintype.card S.G <
      (accepted T (T ⟨.first,k⟩) R K).card ^ 2) :
    ((accepted T (T ⟨.first,k⟩) R K).card : ℝ) / Fintype.card (S.G → S.A) *
      dist (realThird T k R K r σ) (idealThird P) ≤ Walsh.correctionLoss S.I d := by
  obtain ⟨hc,hs⟩ := safe T k R K h
  have hn : Nonempty ↥(passing P.π (columns T (T ⟨.first,k⟩) R)
      (verifier T (T ⟨.first,k⟩) R) R.2 (effective T (T ⟨.first,k⟩) R K)) :=
    inferInstanceAs (Nonempty (Passing T R K k))
  refine le_trans (le_of_eq ?_) (Walsh.passing_bound (T := R.2)
    (M.idx S) M.family hc hs (M.size S) hl σ)
  refine congrArg (fun z => _ * dist z (idealThird P)) ?_
  unfold realThird
  refine congrArg _ (funext fun u => ?_)
  rw [PMF.map_comp]
  refine congrArg (fun f => (𝒰 (Passing T R K k)).map f) (funext fun b => ?_)
  exact third_eq M T R K r σ (T ⟨.first,k⟩) u b.val

end QromOT.BatchOT.Grouped.Shape
