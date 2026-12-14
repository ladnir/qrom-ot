import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import EchoOT.Compressed.GaussianBlock42
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import EchoOT.Compressed.AsymKernel38
import EchoOT.Compressed.AsymRegev38Sum

/-! # Gaussian Regev row programs and their uniform time bounds -/
noncomputable section
namespace EchoOT.BatchOT.FS.Growing38
open EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open scoped NNReal
open Filter
open Asym Asym.Narrow
open Turing.MultiTapeTM ComputableInPolyTime

namespace Regev
open Kernel
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/- Coefficients are little-endian words of width t. A shortened coin
string denotes its zero-extension. No array of size 2^t is constructed. -/
def atWord (v : W) (t i : ℕ) := ofBits ((v.drop (i*t)).take t)
def atBit (v : W) (i : ℕ) := ofBits ((v.drop i).take 1)
def emit (v t i : ℕ) := (BitString.lowBits t v).getD (i % t) false

section
variable {I : Type} {e : I ↪ List Bool} {v : I → W} {t i u : I → ℕ}

theorem atWord_ppt (hv : ComputableInPolyTime v e encBits)
    (ht : GrowthTime.U e t) (hi : GrowthTime.U e i) :
    ComputableInPolyTime (fun x => atWord (v x) (t x) (i x)) e encNat :=
  bitsToNat.comp (bitsTakeWithInput (bitsDropWithInput hv (unary_mul' hi ht)) ht)

theorem atBit_ppt (hv : ComputableInPolyTime v e encBits) (hi : GrowthTime.U e i) :
    ComputableInPolyTime (fun x => atBit (v x) (i x)) e encNat :=
  bitsToNat.comp (bitsTakeWithInput (bitsDropWithInput hv hi) (const 1))

theorem emit_ppt (hu : ComputableInPolyTime u e encNat) (ht : GrowthTime.U e t) (hi : GrowthTime.U e i) :
    ComputableInPolyTime (fun x => emit (u x) (t x) (i x)) e encBool :=
  bitsGetDWithInput (bitsLow ht hu) (unary_mod' hi ht) false
end

/-- The i-th public sample uses the i-th row of A, the shared secret s and one independent Gaussian draw. -/
def keyDot : Pub → ℕ :=
  dot (fun x => n x.1)
    (fun p => atWord p.1.2.1 (width p.1.1) (p.1.2.2.2 / width p.1.1 * n p.1.1 + p.2))
    (fun p => atWord p.1.2.2.1 (width p.1.1) p.2)

/-- The secret occupies the prefix. Every error consumes a separate fixed-width slice. -/
def readError (k : ℕ) (bits : W) (i : ℕ) : ℤ :=
  Gaussian42.draw k (slice bits (n k * width k + i * Gaussian42.tape k) (Gaussian42.tape k))

def pub (x : Pub) :=
  let t := width x.1
  let e := readError x.1 x.2.2.1 (x.2.2.2 / t)
  emit (keyDot x + (e % ((2 ^ t : ℕ) : ℤ)).toNat) t x.2.2.2

theorem keyDot_ppt : ComputableInPolyTime keyDot encPub encNat := by
  have x := fst encPub encUnary
  have i := snd encPub encUnary
  have t := width_ppt.comp x.fst'
  exact dot_ppt (n_ppt.comp (fst _ _))
    (atWord_ppt x.snd'.fst' t (unary_add'
      (unary_mul' (unary_div' x.snd'.snd'.snd' t) (n_ppt.comp x.fst')) i))
    (atWord_ppt x.snd'.snd'.fst' t i)

theorem pub_ppt : ComputableInPolyTime pub encPub encBool := by
  have x := id' (encIn := encPub)
  have t := width_ppt.comp x.fst'
  have i := x.snd'.snd'.snd'
  have r := Gaussian42.tape_ppt.comp x.fst'
  have u := slice_ppt x.snd'.snd'.fst'
    (unary_add' (unary_mul' (n_ppt.comp x.fst') t) (unary_mul' (unary_div' i t) r)) r
  have g := Gaussian42.draw_ppt.comp (x.fst'.prod u)
  exact emit_ppt (binary_add' keyDot_ppt (intBin_emodNat' g (binary_two_pow.comp t))) t i

/-- Each pair (branch, label bit) gets an independent binary subset of samples.
The same subset is reused for the head and tail of that bit. -/
def headDot : Pub → ℕ :=
  dot (fun x => samples x.1)
    (fun p => atWord p.1.2.1 (width p.1.1)
      (p.2 * n p.1.1 + (p.1.2.2.2 / width p.1.1) % n p.1.1))
    (fun p => atBit p.1.2.2.1
      (p.1.2.2.2 / width p.1.1 / n p.1.1 * samples p.1.1 + p.2))

def head (x : Pub) := emit (headDot x) (width x.1) x.2.2.2

theorem headDot_ppt : ComputableInPolyTime headDot encPub encNat := by
  have x := fst encPub encUnary
  have i := snd encPub encUnary
  have t := width_ppt.comp x.fst'
  have d := n_ppt.comp x.fst'
  have j := unary_div' x.snd'.snd'.snd' t
  exact dot_ppt (samples_ppt.comp (fst _ _))
    (atWord_ppt x.snd'.fst' t (unary_add' (unary_mul' i d) (unary_mod' j d)))
    (atBit_ppt x.snd'.snd'.fst' (unary_add'
      (unary_mul' (unary_div' j d) (samples_ppt.comp x.fst')) i))

theorem head_ppt : ComputableInPolyTime head encPub encBool := by
  have x := id' (encIn := encPub)
  exact emit_ppt headDot_ppt (width_ppt.comp x.fst') x.snd'.snd'.snd'

def slot (k : ℕ) (b : Bool) (j : ℕ) := (bif b then label k else 0) + j

theorem slot_ppt {I : Type} {e : I ↪ List Bool} {k j : I → ℕ} {b : I → Bool}
    (hk : GrowthTime.U e k) (hb : ComputableInPolyTime b e encBool) (hj : GrowthTime.U e j) :
    GrowthTime.U e (fun x => slot (k x) (b x) (j x)) :=
  unary_add' (cond' hb (label_ppt.comp hk) (const 0)) hj

def bodyDot : Body → ℕ :=
  dot (fun x => samples x.1)
    (fun p => atWord p.1.2.2.1 (width p.1.1) p.2)
    (fun p => atBit p.1.2.2.2.2.1
      (slot p.1.1 p.1.2.1 (p.1.2.2.2.2.2 / width p.1.1) * samples p.1.1 + p.2))

def body (x : Body) :=
  let t := width x.1
  let i := x.2.2.2.2.2
  emit (bodyDot x + atBit x.2.2.2.1 (i / t) * (2 ^ t / 2)) t i

theorem bodyDot_ppt : ComputableInPolyTime bodyDot encBody encNat := by
  have x := fst encBody encUnary
  have i := snd encBody encUnary
  have t := width_ppt.comp x.fst'
  have j := unary_div' x.snd'.snd'.snd'.snd'.snd' t
  exact dot_ppt (samples_ppt.comp (fst _ _))
    (atWord_ppt x.snd'.snd'.fst' t i)
    (atBit_ppt x.snd'.snd'.snd'.snd'.fst' (unary_add'
      (unary_mul' (slot_ppt x.fst' x.snd'.fst' j) (samples_ppt.comp x.fst')) i))

theorem body_ppt : ComputableInPolyTime body encBody encBool := by
  have x := id' (encIn := encBody)
  have t := width_ppt.comp x.fst'
  have i := x.snd'.snd'.snd'.snd'.snd'
  exact emit_ppt (binary_add' bodyDot_ppt (binary_mul'
    (atBit_ppt x.snd'.snd'.snd'.fst' (unary_div' i t))
    (binary_div' (binary_two_pow.comp t) (const 2)))) t i

def decDot : Dec → ℕ :=
  dot (fun x => n x.1)
    (fun p => atWord p.1.2.2.1 (width p.1.1) p.2)
    (fun p => atWord p.1.2.2.2.1 (width p.1.1)
      (slot p.1.1 p.1.2.1 p.1.2.2.2.2 * n p.1.1 + p.2))

/-- Decode by adding a quarter modulus to the phase and reading its high bit. -/
def dec (x : Dec) :=
  let k := x.1
  let q := 2 ^ width k
  let j := slot k x.2.1 x.2.2.2.2
  let v := atWord x.2.2.2.1 (width k) (2 * n k * label k + j)
  decide (q / 2 - 1 < (v + q + q / 4 - decDot x % q) % q)

theorem decDot_ppt : ComputableInPolyTime decDot encDec encNat := by
  have x := fst encDec encUnary
  have i := snd encDec encUnary
  have t := width_ppt.comp x.fst'
  have j := slot_ppt x.fst' x.snd'.fst' x.snd'.snd'.snd'.snd'
  exact dot_ppt (n_ppt.comp (fst _ _))
    (atWord_ppt x.snd'.snd'.fst' t i)
    (atWord_ppt x.snd'.snd'.snd'.fst' t (unary_add' (unary_mul' j (n_ppt.comp x.fst')) i))

theorem dec_ppt : ComputableInPolyTime dec encDec encBool := by
  have x := id' (encIn := encDec)
  have t := width_ppt.comp x.fst'
  have q := binary_two_pow.comp t
  have j := slot_ppt x.fst' x.snd'.fst' x.snd'.snd'.snd'.snd'
  have v := atWord_ppt x.snd'.snd'.snd'.fst' t (unary_add'
    (unary_mul' (unary_mul' (const 2) (n_ppt.comp x.fst')) (label_ppt.comp x.fst')) j)
  exact binary_lt' (binary_sub' (binary_div' q (const 2)) (const 1))
    (binary_mod' (binary_sub' (binary_add' (binary_add' v q) (binary_div' q (const 4)))
      (binary_mod' decDot_ppt q)) q)

def programs : Algorithms := ⟨pub,head,body,dec⟩
theorem efficient : Efficient programs := ⟨pub_ppt,head_ppt,body_ppt,dec_ppt⟩
abbrev scheme := Kernel.row programs

end Regev

end EchoOT.BatchOT.FS.Growing38
