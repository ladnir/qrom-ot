import QromOT.Grouped.EightPadSlice
import QromOT.Grouped.SaltedEight

/-! # Residual answers in the post-packet execution -/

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

variable {Sid W Ref : Type} [DecidableEq Sid] (E : S.Encoding Sid) (sid : Sid)

variable (n : Nonce) (T : S.Book)

def identify : S.Address → Option ((S.G × Digit) × Seed)
  | ⟨.pad,m,i,j,v⟩ => if m = n then some ((i,j),v) else none
  | _ => none

def dec (u : Word E.address.width) : Option ((S.G × Digit) × Seed) :=
  match E.address.dec u with
  | some (s,a) => if s = sid then identify n a else none
  | none => none

def enc (j : S.G × Digit) (v : Seed) (z : Vector) :=
  E.answer ⟨.pad,n,j.1,j.2,v⟩ z

def remaining (U : S.Book) : Rest E :=
  fun g => E.answerAt sid U (g.answer E.answer E.address.dec)

variable (L : Body S.G) (h : Digest)

omit [DecidableEq Sid] in
theorem lookup (y : Fresh S) (a : S.Address) :
    (match identify n a with
     | none => E.answer a (Split.install (inject n T (y.1,0)) L h a)
     | some (j,v) => enc E n j v (y.2 j.1 j.2 v)) =
      E.answer a (Split.install (inject n T y) L h a) := by
  by_cases hx : a = ⟨.bind,L⟩
  · subst a
    simp [identify,Split.install]
  simp only [Split.install,Function.update_of_ne hx]
  rcases a with ⟨p,x⟩
  cases p with
  | pad =>
    obtain ⟨m,i,j,v⟩ := x
    by_cases hm : m = n
    · subst m; simp [identify,enc,inject]
    · simp [identify,inject,hm]
  | _ => rfl

theorem full_answer (y : Fresh S) (g : GlobalState S Sid) :
    PadSwap.answer (dec E sid n) (enc E n) (fun j => y.2 j.1 j.2)
      (remaining E sid (Split.install (inject n T (y.1,0)) L h) g) =
    remaining E sid (Split.install (inject n T y) L h) g := by
  funext u
  unfold PadSwap.answer remaining dec answerAt
  cases he : E.address.dec u with
  | none => rfl
  | some z =>
    obtain ⟨s,a⟩ := z
    by_cases hs : s = sid
    · subst s
      simp only [↓reduceIte]
      have e := lookup E n T L h y a
      rcases hj : identify n a with _|⟨j,v⟩ <;> rw [hj] at e <;> exact e
    · simp [hs]

def leftover (t : Kept Shifts S.G) : Rest E := fun g =>
  Eight.residual (dec E sid n) (enc E n) t
    (remaining E sid (Split.install (inject n T (t.1,0)) L h) g)

theorem agree (order : Order S) (y : Fresh S) (g : GlobalState S Sid) :
    PadSwap.answer (Eight.select order (dec E sid n))
      (fun j => enc E n (j.1,(order j.1).symm (some j.2)))
      (Eight.separate order y).2 (leftover E sid n T L h (Eight.separate order y).1 g) =
    E.answerAt sid (Split.install (inject n T y) L h) (g.answer E.answer E.address.dec) := by
  unfold leftover
  rw [Eight.answer_eq]
  exact full_answer E sid n T L h y g

end Stop
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding.Transcript.MaskGame
