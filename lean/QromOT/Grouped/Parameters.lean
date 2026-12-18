import QromOT.Grouped.Security
import QromOT.Regev.FSSchedule
/-! # Sufficient numerical conditions for the grouped reduction

The schedule below is a sufficient growing-parameter schedule. The
underlying reduction also accepts other valid Fiat–Shamir budgets.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 900000
variable {P : Params} {S : Shape P}

open FS General.Realization.AsymFS
open scoped Classical

structure Dimensions (S : Shape P) (D : P.Sound) (sec : ℕ) where
  bits : ℕ
  shapes : Fintype.card S.Pattern ≤ 2^bits
  seeds : Fintype.card P.Seed = 2^(sec + (sec + bits + 4))
  digests : Fintype.card (Dig P) = 2^(sec + (sec + bits + 4))
  tweaks : 2^(sec+5) * (Fintype.card S.G * Nat.choose (2 ^ Fintype.card S.I) 2) ≤
    Fintype.card (LinearMap.ker P.π)
  checks : 6 * (sec + 5 + 2*(P.n + D.s)) ≤ D.m - 2*(D.k-1)

open QromOT.BatchOT.Global.AuthenticatedAbsorb
open FS General.Realization.AsymFS
open scoped Classical
variable {Sid W Ref : Type} [DecidableEq Sid] [Wires W] [Fintype Ref] [DecidableEq Ref]
    [Fintype Sid] [∀ x, Nonempty (S.Value x)] [Nonempty P.OutSeed] [Nonempty S.D]
    [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.OutSalt]
    [Nonempty P.Offset] [Nonempty S.codec.Random] [LocalCodec S.codec] [Disclosure S.codec]
    [Nonempty P.RowPub]
    (E : S.Encoding Sid) (sid : Sid) (enc : ProbComp P.EncCoins) (key : ProbComp P.KeyCoins)
    (H : Receiver.Rows.RowHiding P) (hs : Transcript.SeedLaw S) (law : enc.eval = P.encLaw)
    (both : Passive.BothTails P H)
variable [Nonempty P.Seed] [Nonempty (CheckSlice P)] {sec : ℕ} (D : P.Sound)
  (a : Dimensions S D sec) (tr : Translation S)

include hs law both a tr in
theorem of_dimensions : E.Reduction sid enc key H D.s sec := by
  intro AQ AR LA A
  let M := OutputSpec.ofSound D
  refine global_reduction E sid enc key H hs law both D.pad_two M tr
    (dyadicBudgetFor sec a.bits a.seeds a.digests a.shapes) ?_ A
  intro v
  rw [dyadicBudgetFor_sliceNum,dyadicBudgetFor_sliceDen,one_mul]
  refine Shape.rate D sec a.tweaks ?_ v
  rw [M.size S]
  exact separationRoom _ _ _ a.checks

end QromOT.BatchOT.Grouped.Shape.Encoding
