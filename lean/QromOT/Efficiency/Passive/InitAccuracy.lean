import QromOT.Efficiency.Passive.InitNative
import CslibFrontier.Crypto.Negligible.Dyadic

/-! A polynomial multiplicity bound for the actual scalar sampler errors. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.PassiveQPTInit

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact Receiver.Rows CertifiedNetworkCodecs CertifiedProfile
open SimQPT
open HonestQPTFrame (FieldWidths)
open HonestQPTState (TapeFields)
open CertifiedFixedCodec
open Turing.MultiTapeTM
open scoped ENNReal NNReal

variable {F : ℕ → Params} {D : ∀ k, Fields (F k)} {T : ∀ k, TapeFields (F k)}
  {H : ∀ k, RowHiding (F k)} {tail : ∀ k, BitCode (H k).Tail}
  [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  {encS : ∀ k, ProbComp (F k).EncCoins} {keyS : ∀ k, ProbComp (F k).KeyCoins}
  (sc : HonestFields (T := T) (D := D) (tail := tail) encS keyS)

structure ScalarAccuracy where
  bound : ℕ → NNReal
  negligible : Negligible bound
  key : ∀ k, sc.key.error k ≤ bound k
  pad : ∀ k, sc.pad.error k ≤ bound k
  keygen : ∀ k, sc.keygen.error k ≤ bound k
  seed : ∀ k, sc.seed.error k ≤ bound k
  outSeed : ∀ k, sc.outSeed.error k ≤ bound k
  label : ∀ k, sc.label.error k ≤ bound k
  salt : ∀ k, sc.salt.error k ≤ bound k
  odd : ∀ k, sc.odd.error k ≤ bound k
  offset : ∀ k, sc.offset.error k ≤ bound k
  enc : ∀ k, sc.enc.error k ≤ bound k
  outSalt : ∀ k, sc.outSalt.error k ≤ bound k
  tail : ∀ k, sc.tailDraw.error k ≤ bound k
  message : ∀ k, sc.message.error k ≤ bound k

def multiplicity (F : ℕ → Params) (k : ℕ) : ℕ := 18 * Fintype.card (F k).Row + (F k).n + 11

private theorem unaryBound {g : ℕ → ℕ} (h : ComputableInPolyTime g encUnary encUnary) :
    PolynomiallyBounded g := by
  apply PolyBounded.polynomiallyBounded
  change PolyBounded (fun a : ℕ => a) (fun a => g a)
  simpa only [encUnary_apply,List.length_replicate] using h.polyBounded_length

omit [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt] in
theorem multiplicity_poly (w : FieldWidths F D T) : PolynomiallyBounded (multiplicity F) :=
  (((PolynomiallyBounded.const 18).mul (unaryBound w.rows)).add (unaryBound w.n)).add
    (PolynomiallyBounded.const 11)

def simError (a : ScalarAccuracy sc) (k : ℕ) : NNReal :=
  a.bound k * (multiplicity F k : NNReal)

theorem simError_negligible (w : FieldWidths F D T) (a : ScalarAccuracy sc) : Negligible (simError sc a) :=
  a.negligible.mul_polynomiallyBounded (multiplicity_poly w)

set_option maxHeartbeats 1900000 in
theorem primitiveError_bound (w : FieldWidths F D T) (a : ScalarAccuracy sc) (k : ℕ) :
    primitiveError w sc k + (passiveNonce w sc).error k ≤ simError sc a k := by
  let R : ℝ≥0∞ := Fintype.card (F k).Row
  let n : ℝ≥0∞ := (F k).n
  let e : ℝ≥0∞ := a.bound k
  change
    R * (sc.key.error k + (2 * sc.pad.error k + 2 * sc.pad.error k)) +
    sc.seed.error k + sc.outSeed.error k +
    (R * sc.label.error k + (sc.odd.error k + (sc.salt.error k + (sc.offset.error k +
      (sc.offset.error k + (R * sc.enc.error k + sc.outSalt.error k)))))) +
    R * (2 * sc.tailDraw.error k) + (Fintype.card (F k).Check : ℝ≥0∞) * (2 * 0) +
    R * (2 * sc.keygen.error k) + R * sc.label.error k + sc.salt.error k +
    sc.offset.error k + sc.offset.error k + R * sc.enc.error k + 0 +
    n * sc.message.error k + sc.outSalt.error k +
    R * (sc.key.error k + (2 * sc.pad.error k + 2 * sc.pad.error k)) ≤ _
  calc
    _ ≤ R * (e + (2 * e + 2 * e)) + e + e +
        (R * e + (e + (e + (e + (e + (R * e + e)))))) +
        R * (2 * e) + (Fintype.card (F k).Check : ℝ≥0∞) * (2 * 0) +
        R * (2 * e) + R * e + e + e + e + R * e + 0 + n * e + e + R * (e + (2 * e + 2 * e)) := by
      gcongr <;> first | exact a.key k | exact a.pad k | exact a.seed k | exact a.outSeed k |
        exact a.label k | exact a.odd k | exact a.salt k | exact a.offset k | exact a.enc k |
        exact a.outSalt k | exact a.tail k | exact a.keygen k | exact a.message k
    _ = e * (18 * R + n + 11) := by ring
    _ = (simError sc a k : ℝ≥0∞) := by
      simp [simError,multiplicity,R,n,e,ENNReal.coe_mul,Nat.cast_add,Nat.cast_mul]

end QromOT.BatchOT.Global.PassiveQPTInit
