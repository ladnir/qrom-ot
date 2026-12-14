import EchoOT.Compressed.AsymMatrix40

/-! # A uniform conversion from the CSLib matrix encoding to one OT digit -/

noncomputable section
namespace EchoOT.BatchOT.FS.Growing38.Regev

open EchoOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Asym Asym.Narrow Asym.Narrow.Binary38 Kernel
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_prod pi pi_apply pi_map pi_bind
  pi_uniformOfFintype uniformOfFintype_bind_map uniformOfFintype_map_equiv)
open scoped NNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4096

open Overlay.Sender.Delivery (bitBranch branchBit branchBit_bitBranch)

/-- In the CSLib matrix the target is the first column. -/
def coef (k : ℕ) (u : W) (i j : ℕ) := atWord u (width k) (i * (n k + 1) + j)

theorem coef_eq (k : ℕ) (M : Aug k) (i : Fin (samples k)) (j : Fin (n k + 1)) :
    (coef k (Matrix.toBinary M) i.val j.val : Rq k) = M i j := by
  have h : i.val * (n k + 1) + j.val < samples k * (n k + 1) := by
    exact lt_of_lt_of_le (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _)
      (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt))
  have b := Matrix.binaryEntry_toBinary M i j
  unfold Matrix.binaryEntry BitString.listRow at b
  rw [List.take_append_of_le_length (by
    rw [List.length_drop, Matrix.length_toBinary]
    exact Nat.le_sub_of_add_le (by rw [Nat.add_comm, ← Nat.succ_mul]
                                   exact Nat.mul_le_mul_right _ h))] at b
  exact b

def rekey (k : ℕ) (u : W) : Bits (keySize k) := fun j =>
  bitBranch (emit (coef k u (j.val / width k) 0) (width k) j.val)

def rematrix (k : ℕ) (u : W) : Bits (aSize k) := fun j =>
  let r := j.val / width k
  bitBranch (emit (coef k u (r / n k) (r % n k + 1)) (width k) j.val)

def unpack (k : ℕ) (u : W) : RowPair k := (rematrix k u, rekey k u)

theorem unpack_eq (k : ℕ) (M : Aug k) :
    unpack k (Matrix.toBinary M) = (matrixPair k).symm M := by
  apply (matrixPair k).injective
  rw [Equiv.apply_symm_apply]
  funext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · change (atWord (raw (rekey k _)) (width k) i.val : Rq k) = M i 0
    unfold rekey
    erw [atWord_emit (positive k) (fun t => coef k (Matrix.toBinary M) t 0) i,
      ZMod.natCast_mod]
    exact coef_eq k M i 0
  · change matrixPart k (rematrix k _) i j = M i j.succ
    rw [matrixPart_eq]
    let r : Fin (samples k * n k) := finProdFinEquiv (i,j)
    have hr : i.val * n k + j.val = r.val := by simp [r, finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
    rw [hr]
    unfold rematrix
    erw [atWord_emit_of_size (positive k) (matrix_size k)
      (fun t => coef k (Matrix.toBinary M) (t / n k) (t % n k + 1)) r, ZMod.natCast_mod]
    have he := finProdFinEquiv.symm_apply_apply (i,j)
    rw [finProdFinEquiv_symm_apply] at he
    have ha : r.val / n k = i.val := congrArg (fun p => p.1.val) he
    have hb : r.val % n k = j.val := congrArg (fun p => p.2.val) he
    rw [ha,hb]
    exact coef_eq k M i j.succ

theorem raw_bits_ppt {I : Type} {e : I ↪ W} {m : I → ℕ} {f : I × ℕ → Bool}
    (hm : ComputableInPolyTime m e encUnary) (hf : ComputableInPolyTime f (encProd e encUnary) encBool) :
    ComputableInPolyTime (fun x => raw (fun j : Fin (m x) => bitBranch (f (x,j.val)))) e encBits := by
  have h (x : I) : raw (fun j : Fin (m x) => bitBranch (f (x,j.val))) =
      (List.range (m x)).map (fun j => f (x,j)) := by
    rw [show raw (fun j : Fin (m x) => bitBranch (f (x,j.val))) =
      List.ofFn (fun j : Fin (m x) => branchBit (bitBranch (f (x,j.val)))) from code_bits _]
    simp only [branchBit_bitBranch]
    rw [← List.map_coe_finRange_eq_range,List.map_map,← List.ofFn_eq_map]
    rfl
  simp_rw [h]
  exact listToBits.comp (mapWith hf id' (range.comp hm))

variable {I : Type} {e : I ↪ W} {b : I → ℕ} {u : I → W}

theorem coef_ppt (hb : GrowthTime.U e b) (hu : ComputableInPolyTime u e encBits)
    {i j : I → ℕ} (hi : GrowthTime.U e i) (hj : GrowthTime.U e j) :
    ComputableInPolyTime (fun x => coef (b x) (u x) (i x) (j x)) e encNat :=
  atWord_ppt hu (width_ppt.comp hb)
    (unary_add' (unary_mul' hi (unary_add' (n_ppt.comp hb) (const 1))) hj)

theorem rekey_ppt (hb : GrowthTime.U e b) (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x => raw (rekey (b x) (u x))) e encBits := by
  have k := hb.comp (fst e encUnary)
  have t := width_ppt.comp k
  have j := snd e encUnary
  have h := emit_ppt
    (coef_ppt k (hu.comp (fst _ _)) (unary_div' j t) (const 0)) t j
  have g := raw_bits_ppt (keySize_ppt.comp hb) h
  exact g

theorem rematrix_ppt (hb : GrowthTime.U e b) (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x => raw (rematrix (b x) (u x))) e encBits := by
  have k := hb.comp (fst e encUnary)
  have t := width_ppt.comp k
  have d := n_ppt.comp k
  have j := snd e encUnary
  have r := unary_div' j t
  have h := emit_ppt
    (coef_ppt k (hu.comp (fst _ _)) (unary_div' r d) (unary_add' (unary_mod' r d) (const 1))) t j
  have g := raw_bits_ppt (aSize_ppt.comp hb) h
  exact g

end EchoOT.BatchOT.FS.Growing38.Regev
