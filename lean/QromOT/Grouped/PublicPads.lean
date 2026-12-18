import QromOT.Grouped.PublicFlip
/-! # Moving the extra ciphertext masks off the oracle -/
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
open QromOT.BatchOTq.Receiver.Rows
open PadSwap (swap realView fakeView)
open QromOT.BatchOT.Grouped.Shape.Encoding.Transcript (padSet pad_disjoint set_off toggle)

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (B : Base S Sid)
variable (H : RowHiding P) (k : S.First) (s : S.Sender) (u : Correction P)
    (f : P.Pairs → P.Pairs) (v : Tails H S) (T : S.Table)

def response (L : S.Body) :=
  let c := hash T k L
  let δ := s.difference.val + gamma T c
  fixed T s k (L,tags T s c δ) δ u f

def evaluate (L : S.Body) :=
  value sid E Y ρ B T (response k s u f T L)

def stripped :=
  evaluate sid E Y ρ B k s u f T
    (packet H T s k (fun _ _ => false) v (encode T s s.difference.val))

abbrev Extras (S : Shape P) := S.Index → S.I → P.L

variable [Disclosure S.codec] (both : Passive.BothTails P H)

def blank (p : Extras S) (T : S.Table) :=
  packet H T s k (fun _ _ => false) v
    (exposed (S := S) 0 0 (fun j => (none,p j)))

theorem stable_blank (p : Extras S) : Stable (blank H k s v p) := by
  intro U V h
  simp only [blank,packet,h .matrix (by decide) (by decide),h .shared (by decide) (by decide),
    Transcript.same_keys U h]

def onPads (J : S.PadTable) (V : S.View) :=
  value sid E Y ρ B (setPads T J)
    (response k s u f T (packet H T s k (fun _ _ => false) v
      (exposed s.base s.difference.val V)))

include both in
theorem on_real :
    (𝔼 z, 𝔼 J, stripped sid E Y ρ B H k (withSeeds s z) u f v (setPads T J)) =
    𝔼 x : S.Draw, onPads sid E Y ρ B H k s u f v T x.2.1 (realView (fun _ => false) x.1 x.2.1) := by
  simp only [expect_prod,expect_const univ_nonempty]
  refine expect_congr rfl fun z _ => expect_congr rfl fun J _ => ?_
  change evaluate sid E Y ρ B k s u f (setPads T J) (packet H (setPads T J) s k
    (fun _ _ => false) v (encode (setPads T J) (withSeeds s z) s.difference.val)) = _
  rw [← packet_view H both (setPads T J) s k (fun _ _ => false) v s.difference.val z]
  rfl

include both in
theorem on_fake :
    (𝔼 x : S.Draw, onPads sid E Y ρ B H k s u f v T x.2.1 (fakeView (fun _ => false) x)) =
    𝔼 J, 𝔼 p, evaluate sid E Y ρ B k s u f (setPads T J) (blank H k s v p T) := by
  have e (x : S.Draw) : fakeView (fun _ => false) x = fun j => (none,x.2.2 j) := rfl
  simp only [e,expect_prod,expect_const univ_nonempty]
  refine expect_congr rfl fun J _ => Fintype.expect_equiv
    (Equiv.addRight (fun j => branchLabel (S := S) s.base s.difference.val j -
      branchLabel (S := S) 0 0 j)) _ _ fun p => ?_
  unfold onPads evaluate blank
  refine congrArg (fun L => value sid E Y ρ B (setPads T J) (response k s u f T L)) ?_
  apply packet_eq H both
  · simp
  · intro i a
    exact (Disclosure.shift (c := S.codec) (p (i,a)) _ _).symm

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
