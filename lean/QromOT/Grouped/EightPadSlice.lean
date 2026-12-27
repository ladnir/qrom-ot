import QromOT.Grouped.EightPadRoute
import QromOT.Grouped.SaltedEight

/-! # Exact sampling of the nonce-indexed shift and pad tables -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOT.Global.AuthenticatedAbsorb
open QromOT.BatchOT.Grouped.Eight.Ring Protocol
open Cslib.Probability.PMF Finset
open scoped BigOperators Classical
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1800000

variable {S : Suite}
namespace Stop


abbrev Shifts := Digit → FieldVector
abbrev Fresh (S : Suite) := Eight.Slice Shifts S.G
abbrev View8 (S : Suite) := Observed Shifts S.G Head
abbrev Order (S : Suite) := S.G → Digit ≃ Option Other

def extract (n : Nonce) (T : S.Book) : Fresh S := ((table T).shifts n,(table T).pads n)

def inject (n : Nonce) (T : S.Book) (y : Fresh S) : S.Book
  | ⟨.shift,m,a⟩ => if m = n then y.1 a else T ⟨.shift,m,a⟩
  | ⟨.pad,m,i,a,v⟩ => if m = n then y.2 i a v else T ⟨.pad,m,i,a,v⟩
  | u => T u

theorem extract_inject (n : Nonce) (T : S.Book) (y : Fresh S) :
    extract n (inject n T y) = y := by
  refine Prod.ext (funext fun a => ?_) (funext fun i => funext fun a => funext fun v => ?_)
  all_goals simp [extract,table,inject]

theorem read_back (n : Nonce) (T U : S.Book) :
    inject n T (extract n U) = refresh n T U := by
  funext ⟨p,x⟩
  cases p with
  | shift | pad =>
    by_cases h : x.1 = n
    · subst n
      simp [inject,extract,table,refresh,nonceOf]
    · simp [inject,refresh,nonceOf,h]
  | _ => simp [inject,refresh,nonceOf]

theorem uniform_slice (n : Nonce) (T : S.Book) (f : S.Book → ℝ) :
    (𝔼 U, f (refresh n T U)) = 𝔼 y, f (inject n T y) := by
  let flip : S.Book × Fresh S → S.Book × Fresh S := fun x =>
    (inject n x.1 x.2,extract n x.1)
  have inv : Function.Involutive flip := by
    intro x
    dsimp only [flip]
    rw [extract_inject]
    apply Prod.ext
    case snd => rfl
    dsimp only
    funext ⟨p,i⟩
    cases p with
    | pad | shift =>
      by_cases h : i.1 = n
      · subst n; simp [inject,extract,table]
      · simp [inject,h]
    | _ => rfl
  have h := Fintype.expect_equiv inv.toPerm (fun x => f (inject n T (extract n x.1)))
    (fun x => f (inject n T x.2)) (fun _ => rfl)
  rw [QromOT.BatchOTq.expect_prod,QromOT.BatchOTq.expect_prod] at h
  simp only [expect_const univ_nonempty,read_back] at h
  exact h

end Stop
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
