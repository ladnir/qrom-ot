import QromOT.Regev.Sampling.MatrixPort
import QromOT.Regev.Law
import QromOT.Regev.Unpack

/-! The reduction's conversion from a standard decision-LWE matrix. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
namespace QromOT.BatchOT.Global.RegevSampleMatrix

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq FS.Growing
open CertifiedNetworkPorts CertifiedFixedCodec CertifiedPartyUniform
open Turing.MultiTapeTM ComputableInPolyTime

def format : CertifiedSender.MatrixReplyFormat F n samples width port where
  rows k := Fintype.card (F k).Row
  bits k := aSize k + keySize k
  rowIndex k := (F k).rowEnum
  word k := word ((matrix k).prod (F k).keyCode)
  wordLength k x := by
    rw [length_word,BitCode.prod_width,bits_width]
    exact congrArg (aSize k + ·) (bits_width _)
  rowsBound := (RegevField.fieldWidths Regev.scheme).rows.polynomiallyBounded
  bitsBound := (unary_add' aSize_ppt keySize_ppt).polynomiallyBounded
  codec := Regev.matrixPair
  encodeMatrixRow x := Kernel.raw (Regev.rematrix x.1 x.2) ++ Kernel.raw (Regev.rekey x.1 x.2)
  efficientRow := bitsAppend (Regev.rematrix_ppt (fst _ _) (snd _ _))
    (Regev.rekey_ppt (fst _ _) (snd _ _))
  matrixRow k M := by
    change Kernel.raw (Regev.rematrix k (Matrix.toBinary M)) ++ Kernel.raw (Regev.rekey k (Matrix.toBinary M)) = word ((matrix k).prod (F k).keyCode) ((Regev.matrixPair k).symm M)
    erw [← Regev.unpack_eq]
    exact (word_prod (matrix k) (F k).keyCode _ _).symm
  reply k i x := by
    cases i
    change word ((matrix k).prod (F k).keyCode |>.pi (Fintype.card (F k).Row))
      (fun j => x ((F k).rowEnum.symm j)) = _
    rw [SimQPT.packed_vector, List.ofFn_eq_map]

local instance keyCoinsNonempty (k : ℕ) : Nonempty (F k).KeyCoins :=
  ⟨(0 : FS.Growing.Bits (kcSize k))⟩

theorem law (k : ℕ) (keyS : ProbComp (F k).KeyCoins)
    (hk : keyS.eval = Cslib.Probability.PMF.uniformOfFintype (F k).KeyCoins) :
    (CertifiedSender.realRow keyS).map (format.codec k) =
      LWE.publicMatrixLaw (n k) (samples k) (Regev.sampledNoise k) := by
  have hrow : CertifiedSender.realRow keyS = Regev.realRow k := by
    unfold CertifiedSender.realRow Regev.realRow
    rw [hk]
    rfl
  rw [hrow]
  change (Regev.realRow k).map (Regev.matrixPair k) = Regev.realLWE k
  exact Regev.real_law k

end QromOT.BatchOT.Global.RegevSampleMatrix
