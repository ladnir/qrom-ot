import QromOT.Grouped.PublicSlots
/-! # Erasing the unselected halves, with adaptive message submission -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 340000
variable {P : Params} {S : Shape P}

namespace PublicRun
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

open Hidden (Odd Noise Masks)
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (CoreSame avg_le)

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
variable (L : S.Table → S.Body) (k : S.First) (s : S.Sender) (u : Correction P)
    (f : P.Pairs → P.Pairs) (T : S.Table) (δ : Odd P) (w : Noise P) (p : Hidden.Masks P)

def exposedMean :=
  𝔼 δ, 𝔼 T, value sid E Y ρ B T (visible L k s u f T δ)
def openMean :=
  𝔼 T, 𝔼 w, 𝔼 p, value sid E Y ρ B T (openBook L k s u f T w p)
def readCost (P : Params) (Q : ℕ) : ℝ := Q * 2 / √(Fintype.card (Odd P))

variable [Nonempty S.Table] [Nonempty (Odd P)] {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
    (hl : Stable L)
include hl hq in
theorem erase :
    |exposedMean sid E Y ρ B L k s u f - openMean sid E Y ρ B L k s u f| ≤ readCost P Q := by
  have e : exposedMean sid E Y ρ B L k s u f =
      𝔼 T, 𝔼 w, 𝔼 p, 𝔼 δ, value sid E Y ρ B (Hidden.edited (slotView s u T w p) δ)
        (openBook L k s u f T w p) := by
    unfold exposedMean
    let r := fun T w p δ => value sid E Y ρ B (Hidden.edited (slotView s u T w p) δ)
        (openBook L k s u f T w p)
    refine Eq.trans (b := 𝔼 δ, 𝔼 T, 𝔼 w, 𝔼 p, r T w p δ) ?_ ?_
    · refine expect_congr rfl fun δ _ => ?_
      rw [fresh_mean s u δ (fun T => value sid E Y ρ B T (visible L k s u f T δ))]
      simp only [exchange_slots _ _ _ _ _ _ _ _ _ hl,r]
    rw [expect_comm]
    refine expect_congr rfl fun T _ => ?_
    rw [expect_comm]
    exact expect_congr rfl fun w _ => expect_comm ..
  rw [e]
  exact avg_le fun T => avg_le fun w => avg_le fun p =>
    cost sid E Y ρ B hq T _ _ (Hidden.disjoint (slotView s u T w p))
      (Hidden.off (slotView s u T w p)) _

omit [Nonempty S.Table] [Nonempty (Odd P)] in
theorem align (g : P.Pairs → P.Pairs)
    (h : ∀ m, select (f m) (recover s u) = select (g m) (recover s u)) :
    openMean sid E Y ρ B L k s u f = openMean sid E Y ρ B L k s u g := by
  refine expect_congr rfl fun T _ => expect_congr rfl fun w _ => ?_
  let other := fun (h : P.Pairs → P.Pairs) (j : Inputs P) (l : Fin P.n) =>
    h (j.1.getD 0) l (recover s u l + 1)
  refine exchange sid E Y ρ B T _ _
    (fun j => (Equiv.addLeft (other f j)).trans (Equiv.addLeft (other g j)).symm) ?_
  intro j p
  refine ⟨rfl,rfl,rfl,?_⟩
  simp only [openBook,h]
  congr 1
  funext l
  simp [other]

include hl hq in
theorem agree (g : P.Pairs → P.Pairs)
    (h : ∀ m, select (f m) (recover s u) = select (g m) (recover s u)) :
    |exposedMean sid E Y ρ B L k s u f - exposedMean sid E Y ρ B L k s u g| ≤
      2 * readCost P Q := by
  rw [two_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (erase sid E Y ρ B L k s u f hq hl) ?_)
  rw [align sid E Y ρ B L k s u f g h,abs_sub_comm]
  exact erase sid E Y ρ B L k s u g hq hl

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
