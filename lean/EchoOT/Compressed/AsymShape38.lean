import EchoOT.Compressed.AsymCheck38
import EchoOT.BatchOT.FSKeyTrial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

noncomputable section
namespace EchoOT.BatchOT.FS.Asym
open Cslib Turing.MultiTapeTM ComputableInPolyTime

abbrev GrowthTime.U {I : Type} (e : I ↪ List Bool) (n : I → ℕ) := ComputableInPolyTime n e encUnary

namespace Sizing


def label (k n : ℕ) := k + 6 + (n+k)
def shape (k n : ℕ) := 2*k + 2*(n+k)*label k n
def digest (k n : ℕ) := k + (k + shape k n + 4)
def checks (k n : ℕ) := 6*(k + 5 + 2*(n+k))



/-- Uniform arithmetic for the schedule, independently of an encryption family. -/
structure ScheduleGrowth (n : ℕ → ℕ) : Prop where
  rows : GrowthTime.U encUnary (fun k => n k + k)
  checks : GrowthTime.U encUnary (fun k => Sizing.checks k (n k))
  label : GrowthTime.U encUnary (fun k => Sizing.label k (n k))
  salt : GrowthTime.U encUnary (fun k => 2 * k)
  shape : GrowthTime.U encUnary (fun k => Sizing.shape k (n k))
  digest : GrowthTime.U encUnary (fun k => Sizing.digest k (n k))

theorem scheduleGrowth {n : ℕ → ℕ} (hn : GrowthTime.U encUnary n) : ScheduleGrowth n := by
  have i := id' (encIn := encUnary)
  have r := unary_add' hn i
  have s := unary_mul' (const 2) i
  have l := unary_add' (unary_add' i (const 6)) r
  have b := unary_add' s (unary_mul' (unary_mul' (const 2) r) l)
  exact ⟨r, unary_mul' (const 6) (unary_add' (unary_add' i (const 5)) (unary_mul' (const 2) r)),
    l, s, b, unary_add' i (unary_add' (unary_add' i b) (const 4))⟩

/-- A schedule with one transfer per security-parameter unit has growing rows,
labels, checks, and digest width. -/
theorem linearScheduleGrowth : ScheduleGrowth id := scheduleGrowth id'


end Sizing

namespace Narrow.Overlay.Sender.Delivery
def branchBit (v : ZMod 2) : Bool := decide (v = 1)
def bitBranch (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem bitBranch_branchBit (s : ZMod 2) : bitBranch (branchBit s) = s := by
  fin_cases s <;> rfl

@[simp] theorem branchBit_bitBranch (b : Bool) : branchBit (bitBranch b) = b := by
  cases b <;> rfl


end Narrow.Overlay.Sender.Delivery
end EchoOT.BatchOT.FS.Asym
end


/-! # Binary dimensions and wire formats for the growing family -/
noncomputable section
namespace EchoOT.BatchOT.FS.Growing38
open EchoOT.BatchOTq Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC.Quantum
open Asym
abbrev Bits (m : ℕ) := Fin m → ZMod 2
def n (k : ℕ) := k + 1
def rows (k : ℕ) := n k + k
def checks (k : ℕ) := Sizing.checks k (n k)
def tail (k : ℕ) := k + 5 + rows k
def label (k : ℕ) := tail k + 1
def digest (k : ℕ) := Sizing.digest k (n k)
def rowSplit (k : ℕ) : Fin (rows k) ≃ Fin (n k) ⊕ Fin k := finSumFinEquiv.symm
def outRow (k : ℕ) (a : Matrix.Seed (n k) k) (j : Fin (n k)) (i : Fin (rows k)) :=
  (Matrix.family (n k) k).map a (Pi.single (rowSplit k i) 1) j
def column (k : ℕ) (v : Check.Seed (rows k) (checks k)) (j : Fin (checks k)) (i : Fin (rows k)) :=
  v j (Check.ix _ _ i)
def tweak (k : ℕ) (v : Bits (tail k)) : Bits (label k) := Fin.cons 0 v
def bitCode := BitCode.zmod 2 1 (by norm_num)
def bitsCode (d : ℕ) := BitCode.pi d bitCode
def gridCode (r m : ℕ) := BitCode.pi r (bitsCode m)
def pad {m : ℕ} (w : ℕ) (x : Fin m → Bool) (i : Fin w) : Bool :=
  if h : i.val < m then x ⟨i.val,h⟩ else false
def extend {X : Type} (c : BitCode X) (w : ℕ) (v : X) : BitVec w :=
  (bitVecEquiv w).symm (pad w (c.enc v))
theorem extend_inj {X : Type} (c : BitCode X) (w : ℕ) (h : c.width ≤ w) :
    Function.Injective (extend c w) := by
  intro x y e
  have eq := (bitVecEquiv w).symm.injective e
  apply c.enc.injective
  funext i
  simpa [pad, i.isLt] using congrFun eq ⟨i.val,lt_of_lt_of_le i.isLt h⟩
end EchoOT.BatchOT.FS.Growing38
