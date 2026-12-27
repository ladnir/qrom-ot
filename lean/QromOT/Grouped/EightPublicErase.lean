import QromOT.Grouped.EightPublicSlots
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {S : Suite}

namespace PublicRun
open Honest
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype


open Transcript.LateSlots (Odd Tags Outputs overlay)

open QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript (avg_le)
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
variable (T : S.Book) (s : S.TapeS) (k : S.KeysMsg) (r : Rows S.G) (L : Body S.G)
    (u : Correction S.n) (f : S.InputPairs → S.InputPairs)
    (U : Tags S) (V : Outputs S) (δ : Odd S) (w : S.J → Bit) (p : Fin S.n → Msg)

def exposedMean :=
  𝔼 U, 𝔼 V, 𝔼 δ, value sid E Y ρ B (overlay T U V) (visible (overlay T U V) s k r L u f δ)
def openMean :=
  𝔼 U, 𝔼 V, 𝔼 w, 𝔼 p, value sid E Y ρ B (overlay T U V) (openBook T s k r L u f U V w p)
def readCost (S : Suite) (Q : ℕ) : ℝ := Q * 2 / √(Fintype.card (Odd S))

theorem fresh_mean (F : S.Book → ℝ) :
    (𝔼 U, 𝔼 V, F (overlay T U V)) =
      𝔼 U, 𝔼 V, 𝔼 w, 𝔼 p, F (changed T s k r L u U V δ w p) := by
  rw [Slice.resample (ts T s k r L δ) (fun U _ => 𝔼 V, F (overlay T U V))]
  refine expect_congr rfl fun U _ => ?_
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun w _ => ?_
  exact (os s r u δ).resample (fun V _ => F (overlay T ((ts T s k r L δ).write U w) V))

variable {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)
include hq in
theorem erase :
    |exposedMean sid E Y ρ B T s k r L u f - openMean sid E Y ρ B T s k r L u f| ≤ readCost S Q := by
  have e : exposedMean sid E Y ρ B T s k r L u f =
      𝔼 U, 𝔼 V, 𝔼 w, 𝔼 p, 𝔼 δ, value sid E Y ρ B (changed T s k r L u U V δ w p)
        (openBook T s k r L u f U V w p) := by
    unfold exposedMean
    let a := fun U V w p δ => value sid E Y ρ B (changed T s k r L u U V δ w p)
        (openBook T s k r L u f U V w p)
    simp_rw [show ∀ U, (𝔼 V, 𝔼 δ, value sid E Y ρ B (overlay T U V)
      (visible (overlay T U V) s k r L u f δ)) = 𝔼 δ, 𝔼 V, value sid E Y ρ B (overlay T U V)
      (visible (overlay T U V) s k r L u f δ) from fun _ => expect_comm ..]
    rw [expect_comm]
    refine Eq.trans (b := 𝔼 δ, 𝔼 U, 𝔼 V, 𝔼 w, 𝔼 p, a U V w p δ) ?_ ?_
    · refine expect_congr rfl fun δ _ => ?_
      rw [fresh_mean T s k r L u δ (fun X => value sid E Y ρ B X (visible X s k r L u f δ))]
      simp only [exchange_slots,a]
    rw [expect_comm]
    refine expect_congr rfl fun U _ => ?_
    rw [expect_comm]
    refine expect_congr rfl fun V _ => ?_
    rw [expect_comm]
    exact expect_congr rfl fun w _ => expect_comm ..
  rw [e]
  exact avg_le fun U => avg_le fun V => avg_le fun w => avg_le fun p =>
    cost sid E Y ρ B hq (overlay T U V) _ _ (apart T s k r L u)
      (fun δ => off T s k r L u U V δ w p) _

def choose (S : Suite) (r : Rows S.G) (u : Correction S.n) := Split.recover (S := S) r u

theorem align (g : S.InputPairs → S.InputPairs)
    (h : ∀ m j, f m j (choose S r u j) = g m j (choose S r u j)) :
    openMean sid E Y ρ B T s k r L u f = openMean sid E Y ρ B T s k r L u g := by
  refine expect_congr rfl fun U _ => expect_congr rfl fun V _ => expect_congr rfl fun w _ => ?_
  let other := fun (a : S.InputPairs → S.InputPairs) (j : Inputs S) (l : Fin S.n) =>
    a (j.1.getD 0) l (choose S r u l + 1)
  refine exchange sid E Y ρ B (overlay T U V) _ _
    (fun j => (Equiv.addLeft (other f j)).trans (Equiv.addLeft (other g j)).symm) ?_
  intro j p
  refine ⟨rfl,rfl,rfl,Prod.ext rfl ?_⟩
  funext l v
  rcases toggle v (choose S r u l) with rfl|rfl
  · have e : choose S r u l + u.2 l = S.π (outBase (S := S) r u l) := by
      unfold choose Split.recover outBase
      rw [add_right_comm,zmod2_add_self,zero_add]
    simp only [openBook,e,ite_true,h]
  · have e : choose S r u l + 1 + u.2 l ≠ S.π (outBase (S := S) r u l) := by
      unfold choose Split.recover outBase
      rw [add_right_comm _ 1,add_right_comm (u.2 l),zmod2_add_self,zero_add]
      exact zmod2_succ_ne _
    simp [openBook,e,other]

include hq in
theorem agree (g : S.InputPairs → S.InputPairs)
    (h : ∀ m j, f m j (choose S r u j) = g m j (choose S r u j)) :
    |exposedMean sid E Y ρ B T s k r L u f - exposedMean sid E Y ρ B T s k r L u g| ≤
      2 * readCost S Q := by
  rw [two_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (erase sid E Y ρ B T s k r L u f hq) ?_)
  rw [align sid E Y ρ B T s k r L u f g h,abs_sub_comm]
  exact erase sid E Y ρ B T s k r L u g hq

end PublicRun
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
