import QromOT.Grouped.PublicErase
/-! # Hiding both halves of every pair

The public output map is onto. Translating the base along a preimage
of the all-ones vector reverses every selected slot while preserving
all tags and all ciphertext pads. Apply the same erasure on each side.
-/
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
  {d : ℕ} (M : OutputSpec P d)

def retain (a : P.Choice) (m : P.Pairs) : P.Pairs :=
  fun j h => if h = a j then m j h else 0

def partialMean (complement : Bool) :=
  𝔼 r, let t := {s with base := r}
       let a := recover t u
       exposedMean sid E Y ρ B L k t u (retain (if complement then flipChoice a else a))

include M in
theorem reverse :
    partialMean sid E Y ρ B L k s u false = partialMean sid E Y ρ B L k s u true := by
  unfold partialMean exposedMean
  rw [expect_comm]
  conv_rhs => rw [expect_comm]
  refine expect_congr rfl fun δ _ =>
    Fintype.expect_equiv (translateBase (flip M S u.1) δ.val) _ _ fun r => ?_
  let t := {s with base := r}
  let t' := rebase (flip M S u.1) t δ.val
  have ha : flipChoice (recover t' u) = recover t u := by
    unfold t'
    rw [flip_recover]
    funext j
    simp [flipChoice,add_assoc,zmod2_add_self]
  refine expect_congr rfl fun T _ => ?_
  change value sid E Y ρ B T (visible L k t u (retain (recover t u)) T δ) =
    value sid E Y ρ B T (visible L k t' u (retain (flipChoice (recover t' u))) T δ)
  rw [ha]
  simp only [visible,fixed,t',tags_eq _ _ _ _ δ.property,send_eq _ _ _ _ δ.property]

variable [Nonempty S.Table] [Nonempty (Odd P)] {Q : ℕ}
    (hq : OracleComp.IsCostBounded (E.count W) Y Q) (hl : Stable L)

include M hl hq in
theorem both_halves :
    |(𝔼 r, exposedMean sid E Y ρ B L k {s with base := r} u (data P false)) -
     (𝔼 r, exposedMean sid E Y ρ B L k {s with base := r} u (data P true))| ≤
        4 * readCost P Q := by
  rw [show (4:ℝ) = 2+2 by norm_num,add_mul]
  refine (abs_sub_le _ (partialMean sid E Y ρ B L k s u false) _).trans (add_le_add ?_ ?_)
  · refine avg_le fun r => agree sid E Y ρ B L k {s with base := r} u _ hq hl _ fun m => ?_
    funext i
    simp [data,select,retain]
  · rw [reverse sid E Y ρ B L k s u M]
    refine avg_le fun r => agree sid E Y ρ B L k {s with base := r} u _ hq hl _ fun m => ?_
    funext i
    simp [data,select,retain,flipChoice]

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
