import QromOT.Grouped.EightMessage
import QromOT.Grouped.EightBanks
/-! # Uniform corrections and the complementary choice of base labels -/
noncomputable section
namespace QromOT.BatchOT.Grouped.Eight.Suite.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open Protocol QromOT.BatchOTq QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {S : Suite}

namespace PublicRun
open Transcript.LateSlots
open Finset Cslib.Probability.PMF
open scoped Classical BigOperators
local notation "𝒰" => Cslib.Probability.PMF.uniformOfFintype

open FS.Growing.Matrix
variable {d : ℕ} (M : SenderGame.OutputSpec S d)

include M in
theorem onto (v : Bits S.n) (y : (Bits S.n)) :
    ∃ t : S.G × Index → ZMod 2, ∀ j, dot (S.B v j) t = y j := by
  obtain ⟨x,hx⟩ := M.family.onto v y
  refine ⟨x ∘ M.idx.symm, fun j => ?_⟩
  have f := M.apply v j (fun i => (x ∘ M.idx.symm) i • S.one)
  have e : S.π ∘ (fun i => (x ∘ M.idx.symm) i • S.one) ∘ M.idx = x := by
    ext
    simp [S.odd]
  rw [e,hx] at f
  simpa [mix,dot,S.odd] using f

def allBits (S : Suite) : (S.G → Digit) ≃ (S.G × Index → ZMod 2) where
  toFun := Function.uncurry
  invFun := Function.curry
  left_inv _ := rfl
  right_inv _ := rfl

def liftBits (v : Bits S.n) (y : (Bits S.n)) := (onto M v y).choose
def shift (v : Bits S.n) (y : (Bits S.n)) :=
  ((allBits S).trans (Equiv.addRight (liftBits M v y))).trans (allBits S).symm

def linear (S : Suite) (v : Bits S.n) (b : S.G → Digit) : (Bits S.n) :=
  fun j => dot (S.B v j) (Function.uncurry b)

theorem linear_shift (v : Bits S.n) (y : (Bits S.n)) (b : S.G → Digit) :
    linear S v (shift M v y b) = linear S v b + y := by
  have eq : Function.uncurry (shift M v y b) = Function.uncurry b + liftBits M v y :=
    (allBits S).apply_symm_apply _
  funext j
  have e := (onto M v y).choose_spec j
  simp only [linear,eq,Pi.add_apply]
  rw [← e]
  simp only [liftBits,dot,Pi.add_apply,mul_add,sum_add_distrib]


end PublicRun
end QromOT.BatchOT.Grouped.Eight.Suite.Encoding
