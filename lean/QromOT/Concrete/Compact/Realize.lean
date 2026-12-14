import QromOT.Concrete.Compact.Sender
import QromOT.Concrete.Compact.Receiver
import QromOT.Concrete.Reference.Compact169

/-!
# Local QROM realization with the exact honest-decoding term

The only unpriced term is the worst probability of an honest batch decryption
failure at this profile. Taking the maximum in the honest experiment rather than
assuming a decoding bound keeps the quantum realization independent of any
unverified numerical estimate.
-/

noncomputable section

namespace QromOT.BatchOT.Soft169

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability.PMF
  Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open BatchOTq BatchOTq.Final Field64 Finset
open scoped NNReal BigOperators
variable (encode : Label → Word) (decode : (Fin 317 → ℤ) → Label)

abbrev DecInputs (P : Params) := (P.Row → ZMod 2) × (P.Row → ZMod 2 → P.L) × (P.Row → P.Key)

/-- Probability that at least one honest selected decryption is wrong, for fixed
choices, two labels per row, and arbitrary sibling keys. -/
def honestError (P : Params) (x : DecInputs P) : ℝ :=
  𝔼 A : P.Row → P.RowPub, 𝔼 DU : P.SharedPub, 𝔼 D₀ : P.Offset, 𝔼 D₁ : P.Offset,
    averagePi P.keyLaw fun kc => averagePi P.encLaw fun ec =>
      if ∃ i, P.dec DU (P.secret (kc i))
          (P.encrypt (A i) DU (fun a => if a = x.1 i then P.pubKey (A i) (kc i) else x.2.2 i)
            (x.2.1 i) (P.offset D₀ D₁) (ec i)) (x.1 i) (P.offset D₀ D₁ (x.1 i)) ≠ x.2.1 i (x.1 i)
      then (1 : ℝ) else 0

/-- Exact parameter-dependent honest-decoding charge over the entire batch. -/
def decFail (P : Params) := Finset.univ.sup' Finset.univ_nonempty (honestError P)

theorem honestError_le (P : Params) (x : DecInputs P) : honestError P x ≤ decFail P :=
  Finset.le_sup' (honestError P) (Finset.mem_univ x)

def sound : (batchWith encode decode).Sound where
  pi_surjective := Profile.pi0_surjective
  pad_two := fun x => add_self_eq_zero_of_zmod2 (L := Fin 576 → ZMod 2) x
  tweakEquiv := Instance.tweakEquiv
  tweak_eq := fun _ => rfl
  F := F64
  checkFieldDecEq := Instance.decEqF64
  k := 3
  m := 1989
  checkEquiv := Equiv.refl _
  pack := pack169
  pack_injective := pack169_injective
  points := point
  points_injective := point_injective
  checkWords := Instance.checkWords
  column_eq := fun _ _ => rfl
  s := 41
  rowSplit := Profile.rows
  output := OutputFamily.pair blk128 P41 blk128_injective P41_surjective
  outRow_eq := fun ab j i => Instance.outRow_eq ab j i
  decFail := decFail (batchWith encode decode)
  dec_correct := by
    intro b μ other
    have h := honestError_le (batchWith encode decode) (b,μ,other)
    dsimp only [honestError] at h
    exact h

/-- Four static corruption cases with the compact machines, parameterized by the
actual codec, at the exact honest-decoding error. -/
theorem realizes_keygame :
    let P := batchWith encode decode
    let encS : ProbComp P.EncCoins := ProbComp.uniform EncCoins
    let keyS : ProbComp P.KeyCoins := ProbComp.uniform KeyCoins
    let cfg := Soft169.Sender.config encode decode
    let H := Soft169.Receiver.rowHiding encode decode
    QRealizesUpTo (batchOT P encS keyS)
      ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty))
      (simPoly (Compact.Dispatch.simConst P 1 1))
      (εAll (BatchOTq.Receiver.Case.receiverBound P H)
        (BatchOTq.Sender.Case.senderBound P (169/2^271) Batch169.ps169 (1/2^41))
        (BatchOTq.Passive.εP P (sound encode decode) H))
      (fun _ : Fin 1 => BatchOTq.Sender.KeyGame P keyS)
      (fun A => idealAdvC A (Compact.Dispatch.simAll P encS keyS cfg H))
      (fun A _ => Compact.Dispatch.redC keyS A (fun _ => Compact.Dispatch.redSel P encS keyS H))
      (redPoly (Compact.Dispatch.redConst P 1 1)) := by
  apply batchOT_realizesUpTo_compact
  · exact ProbComp.eval_uniform _
  · exact ProbComp.eval_uniform _
  · exact fun _ _ _ _ _ _ => rfl
  · intro A DU k μ μ' D e v0 v1
    rfl
  · exact fun i => List.mem_finRange i
  · exact Soft169.Sender.cfg_solver encode decode
  · exact Batch169.zeroBound169
  · exact Batch169.sepBound169
  · exact Batch169.rankBound169
  · exact uniform_isQueryBounded _
  · exact uniform_isQueryBounded _

end QromOT.BatchOT.Soft169
