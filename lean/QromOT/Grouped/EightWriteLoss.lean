import QromOT.Grouped.EightDisclosureClock
import QromOT.Grouped.EightFirstShift

/-! # Averaging the programming loss without a factor for the number of cells -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000
variable {S : Suite}

namespace Checkpoint
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
  (E : S.Encoding Sid) (sid : Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
  (T : S.Book) (k : S.KeysMsg) (z : S.Masks) (K : SenderGame.Secrets S)
  (g : GlobalState S Sid)


theorem mean_draw {α : Type} [Fintype α] [Nonempty α] (f : α → PMF Bool) :
    (((𝒰 α).bind f) true).toReal = 𝔼 x, (f x true).toReal := by
  rw [bind_apply_toReal]
  exact average_uniform _

theorem common {α : Type} [Fintype α] (p : PMF α) {f h : α → PMF Bool} {δ : ℝ}
    (hb : ∀ a, |(f a true).toReal - (h a true).toReal| ≤ δ) :
    |(p.bind f true).toReal - (p.bind h true).toReal| ≤ δ := by
  rw [bind_apply_toReal,bind_apply_toReal]
  exact average_gap_le p hb

def once (delayed : Bool) (f : Rule S) :=
  let U := patched T k z K
  let v := if delayed then scene T U else fun _ => U
  closed (E.compile sid v (step k f) Y (.inl {}) g) ρ

variable (f : S.KeysMsg → S.Masks → Rule S)
  {Q : ℕ} (hq : OracleComp.IsCostBounded (E.count W) Y Q)

def drawn (delayed : Bool) :=
  (𝒰 S.KeysMsg).bind fun a => (𝒰 S.Masks).bind fun b =>
    once E sid Y ρ T a b K g delayed (f a b)

include hq in
theorem write_loss :
    |(drawn E sid Y ρ T K g f false true).toReal -
      (drawn E sid Y ρ T K g f true true).toReal| ≤ Q * 2 / √(Fintype.card Pad) := by
  simp only [drawn,mean_draw]
  rw [Translation.average,Translation.average (fun k z => (once E sid Y ρ T k z K g true (f k z) true).toReal)]
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun a _ => ?_)
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans (expect_le univ_nonempty fun b _ => ?_)
  let ks := fun n => Translation.packet n a
  let zs := fun n => Translation.masks S n b
  let all := fun n => patched T (ks n) (zs n) K
  let h := beforeWrite T ks (fun n => f (ks n) (zs n)) all
    (Translation.marks a b) (Translation.disjoint a b)
    (Translation.off a b T (SenderGame.publicAt T K))
  exact h.loss E sid Y g Ref hq ρ (.inl {})

end Checkpoint
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
