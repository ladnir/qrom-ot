import QromOT.Grouped.PublicPiece
import QromOT.Grouped.Message
/-! # Uniform corrections and the complementary choice of base labels -/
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

open FS.Growing.Matrix
variable {d : ℕ} (M : OutputSpec P d)

include M in
theorem onto (v : P.OutSeed) (y : P.Choice) :
    ∃ t : P.Row → ZMod 2, ∀ j, dot (P.outRow v j) t = y j := by
  obtain ⟨x,hx⟩ := M.family.onto v y
  refine ⟨x ∘ M.row.symm, fun j => ?_⟩
  rw [M.apply, ← hx]
  simp [Function.comp_assoc]

def allBits (S : Shape P) : (S.G → S.A) ≃ (P.Row → ZMod 2) where
  toFun := bit
  invFun x i := S.bits.symm (fun j => x (S.coord (i,j)))
  left_inv := by intro x; funext i; simp [bit]
  right_inv := by
    intro x; funext p; obtain ⟨⟨i,j⟩,rfl⟩ := S.coord.surjective p
    simp [bit]

def liftBits (v : P.OutSeed) (y : P.Choice) := (onto M v y).choose
def shift (S : Shape P) (v : P.OutSeed) (y : P.Choice) :=
  ((allBits S).trans (Equiv.addRight (liftBits M v y))).trans (allBits S).symm

def linear (v : P.OutSeed) (b : S.G → S.A) : P.Choice :=
  fun j => dot (P.outRow v j) (bit b)

theorem linear_shift (v : P.OutSeed) (y : P.Choice) (b : S.G → S.A) :
    linear v (shift M S v y b) = linear v b + y := by
  have eq : bit (shift M S v y b) = bit b + liftBits M v y :=
    (allBits S).apply_symm_apply _
  funext j
  have e := (onto M v y).choose_spec j
  simp only [linear,eq,Pi.add_apply]
  rw [← e]
  simp only [liftBits,dot,Pi.add_apply,mul_add,sum_add_distrib]

def flipChoice (c : P.Choice) : P.Choice := fun j => c j + 1

def flip (S : Shape P) (v : P.OutSeed) :=
  (allBits S).symm (liftBits M v (fun _ => 1))

theorem flip_recover (s : S.Sender) (δ : Hidden.Odd P) (u : Correction P) :
    recover (rebase (flip M S u.1) s δ.val) u = flipChoice (recover s u) := by
  have he : bit (flip M S u.1) = liftBits M u.1 (fun _ => 1) :=
    (allBits S).apply_symm_apply _
  funext j
  change u.2 j + P.π (mix (P.outRow u.1 j) (eff s.base (fun _ => δ.val)
      (bit (flip M S u.1)))) = _
  rw [he,mix_eff_const,liftBits,(onto M u.1 (fun _ => 1)).choose_spec j,one_smul,map_add,δ.property]
  exact (add_assoc ..).symm

end PublicRun
end QromOT.BatchOT.Grouped.Shape.Encoding
