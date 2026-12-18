import QromOT.Grouped.BodyBound
import QromOT.Grouped.HiddenGate

/-! # Switching the odd difference after the packet switch -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

namespace Transcript
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype
open QromOT.BatchOTq.Receiver.Rows
open Hidden (Odd Masks Noise)


variable (T : S.Table) (s : S.Sender) (h : BitVec P.wb) (δ : Odd P)

def toggle (ρ : P.Seed) : Equiv.Perm (Odd P) :=
  (show Function.Involutive (fun d : Odd P =>
    (⟨d.val + gamma T ρ, odd T {s with difference := d} ρ⟩ : Odd P)) from by
      intro d
      exact Subtype.ext (by simp only [add_assoc,add_self_eq_zero_of_zmod2,add_zero])).toPerm

def literal : Strategy S where
  first k := (splitBody T s k h,tags T s (preview T k h) δ.val)
  last _ M := send T s M δ.val

def ordinary := switch T (bound T s h)

variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (sid : Sid) (E : S.Encoding Sid) (Y : E.CallerProgram W Bool) (ρ : Device W Ref)
    (g : GlobalState S Sid)


theorem difference_swap [Nonempty S.First] :
    (𝔼 d, bodyScore sid E Y ρ g {s with difference := d} h T true) =
      𝔼 d, score sid E Y ρ g (ordinary T s h) (literal T s h d) := by
  unfold bodyScore setupScore
  simp only [score_sum sid E Y ρ g keyOf,expect_sum_comm]
  refine sum_congr rfl fun j _ =>
    Fintype.expect_equiv (toggle T s (preview T (pick j) h)) _ _ fun d => ?_
  apply switch_eq
  rintro k rfl
  exact ⟨rfl,rfl,rfl⟩

/-- Neither the output masks nor the tag random oracle determine the ciphertexts. -/
def CoreSame (U : S.Table) := ∀ (p : Purpose), p ≠ .tag → p ≠ .output →
  ∀ x, U ⟨p,x⟩ = T ⟨p,x⟩

theorem same_preview {U : S.Table} (eq : CoreSame T U) (k : S.First) :
    preview U k h = preview T k h := by
  unfold preview
  rw [eq .challenge (by decide) (by decide),eq .first (by decide) (by decide)]

theorem same_keys {U : S.Table} (eq : CoreSame T U) (k : S.First) (i : S.G) :
    keys U k i = keys T k i := by
  funext a
  change (k i).1 + U ⟨.outer,i,a,(S.cells i).zPad S.layout U (k i) a⟩ = _
  rw [eq .outer (by decide) (by decide)]
  have hz : (S.cells i).zPad S.layout U (k i) a =
      (S.cells i).zPad S.layout T (k i) a := by
    unfold Cells.zPad
    have hh : U ((S.cells i).addr S.layout (k i) a) =
        T ((S.cells i).addr S.layout (k i) a) :=
      eq .inner (by decide) (by decide) _
    rw [hh]
  rw [hz]
  rfl

theorem same_body {U : S.Table} (eq : CoreSame T U) (k : S.First) :
    splitBody U s k h = splitBody T s k h := by
  have hpad : Shape.pad U = Shape.pad T := funext fun _ => funext fun _ => funext fun _ =>
    eq .pad (by decide) (by decide) _
  unfold splitBody
  rw [same_preview T h eq]
  have hh (d : P.L) : Shape.heads U s k d = Shape.heads T s k d := by
    funext i j
    simp only [Shape.heads,encode,eq .matrix (by decide) (by decide),
      eq .shared (by decide) (by decide),same_keys T eq,hpad]
  simp only [body,hh,encode,gamma,eq .tweak (by decide) (by decide),hpad]

theorem ordinary_off (U : S.Table) (eq : CoreSame T U) (x : Log S) (a : S.Address)
    (ha : U a = T a) : ordinary U s h x a = ordinary T s h x a := by
  have core : ∀ k, bound U s h k a = bound T s h k a := by
    intro k
    unfold bound
    rw [same_body T s h eq]
    exact same_install _ _ _ _ _ ha
  rcases x with ⟨_|_|_,_⟩ <;> first | exact ha | exact core _

end Transcript
end QromOT.BatchOT.Grouped.Shape.Encoding
