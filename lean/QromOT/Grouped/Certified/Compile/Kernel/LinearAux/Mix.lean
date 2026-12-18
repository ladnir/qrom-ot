import QromOT.Regev.Encoding.Algebra
import QromOT.Efficiency.Execution.PartyUniformVector
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

/-! # X1k2 (part 1): generic words for `𝔽₂`-linear algebra on bit codes

Words of bit vectors `Bits m` under `bitsCode m` (one bit per coordinate, `branchBit`), and of
tuples of them under `(bitsCode m).pi r` (consecutive blocks):

* `addWord u v`: coordinatewise XOR (`addWord_exact`; `addWord_pi` for tuples of any code with
  an XOR law);
* `maskAddWord u b v`: `u + b • v` for a branch bit `b` (`maskAddWord_exact`);
* `mixBy m d bit xs`: the binary combination `∑ i < m, a i • x i` of the `m` blocks of width `d`
  of `xs`, where `bit i` is the bit of the coefficient `a i` (`mixBy_exact`). It is a left fold
  over `List.range m` with an accumulator of width at most `d` (`mixBy_ppt`).

Every word function is total on arbitrary words; exactness holds on canonical words.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay.LinearWord

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq FS.Growing FS.Asym.Narrow.BinaryWords
open QromOT.BatchOT.Global
open CertifiedPartyUniform (blockAt ofFn_block length_word)
open CertifiedNetworkPorts (word)
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit bitBranch)

/-! ## Words of bit vectors and tuples -/

theorem word_bits {m : ℕ} (x : Bits m) :
    word (bitsCode m) x = List.ofFn (fun i => branchBit (x i)) :=
  code_bits x

theorem length_bits {m : ℕ} (x : Bits m) : (word (bitsCode m) x).length = m := by
  rw [word_bits, List.length_ofFn]

/-- Block `i` of a tuple word is the word of component `i`. -/
theorem blockAt_pi {X : Type} (c : BitCode X) {r : ℕ} (v : Fin r → X) (i : Fin r) :
    blockAt c.width (word (c.pi r) v) i = word c (v i) := by
  change blockAt c.width (List.ofFn (BitCode.unblock fun i => c.enc (v i))) i =
    List.ofFn (c.enc (v i))
  rw [← ofFn_block _ i, BitCode.block_unblock]

/-- Block `i` of a tuple of bit vectors. -/
theorem blockAt_bits {m r : ℕ} (v : Fin r → Bits m) (i : Fin r) :
    blockAt m (word ((bitsCode m).pi r) v) i = word (bitsCode m) (v i) := by
  have h := blockAt_pi (bitsCode m) v i
  rwa [show (bitsCode m).width = m from Nat.mul_one m] at h

/-! ## Addition -/

/-- Coordinatewise XOR. -/
def addWord (u v : List Bool) : List Bool := u.zipWith Bool.xor v

theorem addWord_ppt {I : Type} {e : I ↪ List Bool} {u v : I → List Bool}
    (hu : ComputableInPolyTime u e encBits) (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun x => addWord (u x) (v x)) e encBits :=
  bitsZipWithInput Bool.xor hu hv

theorem addWord_exact {m : ℕ} (a b : Bits m) :
    addWord (word (bitsCode m) a) (word (bitsCode m) b) = word (bitsCode m) (a + b) :=
  code_add a b

theorem length_addWord_le (u v : List Bool) : (addWord u v).length ≤ u.length := by
  simp [addWord, List.length_zipWith]

/-- A tuple code inherits an XOR law from its component code. -/
theorem addWord_pi {X : Type} [Add X] (c : BitCode X)
    (hc : ∀ a b, addWord (word c a) (word c b) = word c (a + b)) {r : ℕ} (a b : Fin r → X) :
    addWord (word (c.pi r) a) (word (c.pi r) b) = word (c.pi r) (a + b) := by
  have hp : ∀ (a b : X) t, Bool.xor (c.enc a t) (c.enc b t) = c.enc (a + b) t := by
    intro a b
    have h := hc a b
    change (List.ofFn (c.enc a)).zipWith Bool.xor (List.ofFn (c.enc b)) =
      List.ofFn (c.enc (a + b)) at h
    rw [zipOfFn] at h
    exact congrFun (List.ofFn_injective h)
  change (List.ofFn (BitCode.unblock fun i => c.enc (a i))).zipWith Bool.xor
      (List.ofFn (BitCode.unblock fun i => c.enc (b i))) =
    List.ofFn (BitCode.unblock fun i => c.enc ((a + b) i))
  rw [zipOfFn]
  congr 1
  funext t
  exact hp _ _ _

/-- Tuples of bit vectors. -/
theorem addWord_bitsPi {m r : ℕ} (a b : Fin r → Bits m) :
    addWord (word ((bitsCode m).pi r) a) (word ((bitsCode m).pi r) b) =
      word ((bitsCode m).pi r) (a + b) :=
  addWord_pi _ (fun a b => addWord_exact a b) a b

/-- `u + b • v`. -/
def maskAddWord (u : List Bool) (b : Bool) (v : List Bool) : List Bool :=
  if b then addWord u v else u

theorem maskAddWord_ppt {I : Type} {e : I ↪ List Bool} {u v : I → List Bool} {b : I → Bool}
    (hu : ComputableInPolyTime u e encBits) (hb : ComputableInPolyTime b e encBool)
    (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun x => maskAddWord (u x) (b x) (v x)) e encBits :=
  hb.ite (addWord_ppt hu hv) hu

theorem maskAddWord_exact {m : ℕ} (a : Bits m) (c : ZMod 2) (b : Bits m) :
    maskAddWord (word (bitsCode m) a) (branchBit c) (word (bitsCode m) b) =
      word (bitsCode m) (a + c • b) := by
  unfold maskAddWord
  fin_cases c
  · change (if false = true then _ else _) = _
    simp
  · change (if true = true then _ else _) = _
    simp only [ite_true, addWord_exact]
    congr 1
    change a + b = a + (1 : ZMod 2) • b
    rw [one_smul]

/-! ## Binary combinations of blocks -/

/-- One step of `mixBy`: add block `i` if its coefficient bit is set. -/
def mixStep (d : ℕ) (bit : ℕ → Bool) (xs acc : List Bool) (i : ℕ) : List Bool :=
  maskAddWord acc (bit i) (blockAt d xs i)

/-- `∑ i < m, a i • x i` over the blocks of width `d` of `xs`. -/
def mixBy (m d : ℕ) (bit : ℕ → Bool) (xs : List Bool) : List Bool :=
  (List.range m).foldl (mixStep d bit xs) (List.replicate d false)

theorem mixBy_ppt {I : Type} {e : I ↪ List Bool} {m d : I → ℕ} {bit : I × ℕ → Bool}
    {xs : I → List Bool}
    (hm : ComputableInPolyTime m e encUnary) (hd : ComputableInPolyTime d e encUnary)
    (hbit : ComputableInPolyTime bit (encProd e encUnary) encBool)
    (hxs : ComputableInPolyTime xs e encBits) :
    ComputableInPolyTime (fun x => mixBy (m x) (d x) (fun i => bit (x, i)) (xs x)) e encBits := by
  let encS := encProd (encProd e encBits) encUnary
  have hx : ComputableInPolyTime (fun p : (I × List Bool) × ℕ => p.1.1) encS e :=
    (fst _ _).comp (fst _ _)
  have ha : ComputableInPolyTime (fun p : (I × List Bool) × ℕ => p.1.2) encS encBits :=
    (snd _ _).comp (fst _ _)
  have hi : ComputableInPolyTime (fun p : (I × List Bool) × ℕ => p.2) encS encUnary := snd _ _
  have hblock : ComputableInPolyTime
      (fun p : (I × List Bool) × ℕ => blockAt (d p.1.1) (xs p.1.1) p.2) encS encBits :=
    bitsTakeWithInput (bitsDropWithInput (hxs.comp hx) (unary_mul' hi (hd.comp hx))) (hd.comp hx)
  have hstep : ComputableInPolyTime
      (fun p : (I × List Bool) × ℕ =>
        mixStep (d p.1.1) (fun i => bit (p.1.1, i)) (xs p.1.1) p.1.2 p.2) encS encBits :=
    maskAddWord_ppt ha (hbit.comp (hx.prod hi)) hblock
  exact foldlWith_inv id' (range.comp hm) ((bitsReplicate false).comp hd) hstep
    (fun x acc => acc.length ≤ d x) (fun x => by simp)
    (fun x acc i _ h => by
      unfold mixStep maskAddWord
      split
      · exact (length_addWord_le _ _).trans h
      · exact h)
    hd.polyBounded (fun x acc h => by simpa using h)

/-- The fold over the first `t` blocks. -/
private theorem mixBy_fold {m d : ℕ} (a : Fin m → ZMod 2) (c : Fin m → Bits d) (bit : ℕ → Bool)
    (hbit : ∀ i : Fin m, bit i.val = branchBit (a i)) (t : ℕ) (ht : t ≤ m) :
    (List.range t).foldl (mixStep d bit (word ((bitsCode d).pi m) c)) (List.replicate d false) =
      word (bitsCode d) (∑ i ∈ Finset.range t,
        if h : i < m then a ⟨i, h⟩ • c ⟨i, h⟩ else 0) := by
  induction t with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty]
    exact (code_zero d).symm
  | succ t ih =>
    have ht' : t < m := ht
    rw [List.range_succ, List.foldl_append, ih (by omega), Finset.sum_range_succ]
    simp only [ht', ↓reduceDIte, List.foldl_cons, List.foldl_nil, mixStep]
    rw [hbit ⟨t, ht⟩, blockAt_bits c ⟨t, ht⟩, maskAddWord_exact]

theorem mixBy_exact {m d : ℕ} (a : Fin m → ZMod 2) (c : Fin m → Bits d) (bit : ℕ → Bool)
    (hbit : ∀ i : Fin m, bit i.val = branchBit (a i)) :
    mixBy m d bit (word ((bitsCode d).pi m) c) = word (bitsCode d) (mix a c) := by
  rw [mixBy, mixBy_fold a c bit hbit m le_rfl, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [i.isLt, ↓reduceDIte]

end QromOT.BatchOT.Grouped.Lattice.FourWay.LinearWord
