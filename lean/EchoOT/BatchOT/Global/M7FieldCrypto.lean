import EchoOT.BatchOT.Global.M7FieldKernel
import EchoOT.BatchOT.Global.M7SampleCoeffShape

/-! The growing binary field suite on the real authenticated OT encodings. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
namespace EchoOT.BatchOT.Global.M7Field

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open FS.Growing38 FS.Asym.Narrow.Binary38 EchoOT.BatchOTq M6PartyUniform
open M6NetworkPorts (word)
open M6HonestQPTField
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit)

private theorem prefix_extended {X : Type} (c : BitCode X) (w : ℕ)
    (h : c.width ≤ w) (x : X) :
    (List.ofFn (bitVecEquiv w (extend c w x))).take c.width = word c x := by
  rw [extend, Equiv.apply_symm_apply]
  exact padWord_take h _

private theorem prefix_bits {m w : ℕ} (h : m ≤ w) (x : Bits m) :
    (List.ofFn (bitVecEquiv w (extend (bitsCode m) w x))).take m = word (bitsCode m) x := by
  have ht := prefix_extended (bitsCode m) w ((bits_width m).trans_le h) x
  rw [bits_width] at ht
  exact ht

def prefixProgram (m : ℕ → ℕ) (t : ComputableInPolyTime m encUnary encUnary) :
    Program (ℕ × Word) Word encSized encBits where
  run x := x.2.take (m x.1)
  ppt := bitsTakeWithInput (ComputableInPolyTime.snd _ _) (t.comp (ComputableInPolyTime.fst _ _))

def indexValue (bound : ℕ) (w : Word) : ℕ := min bound (ofBits w)

theorem indexValue_ppt {I : Type} {c : I ↪ Word} {n : I → ℕ} {w : I → Word}
    (hn : ComputableInPolyTime n c encUnary) (hw : ComputableInPolyTime w c encBits) :
    ComputableInPolyTime (fun x => indexValue (n x) (w x)) c encUnary :=
  binary_min_unary' hn (bitsToNat.comp hw)

theorem indexValue_fin (n w : ℕ) (h : n ≤ 2 ^ w) (i : Fin n) :
    indexValue n (word (BitCode.fin n w h) i) = i.val := by
  change min n (ofBits (List.ofFn (BitCode.natBits w i.val))) = i.val
  have he : ∀ u : Fin w → Bool, ofBits (List.ofFn u) = BitCode.bitsVal u := by
    intro u
    rw [ofBits_ofFn, BitCode.bitsVal, BitString.toNat_equivBitVec_eq_equivFin]
  rw [he, BitCode.bitsVal_natBits, Nat.mod_eq_of_lt (i.isLt.trans_le h), Nat.min_eq_right i.isLt.le]

private theorem indexValue_row (R : Row) (k : ℕ) (i : Fin (rows k)) :
    indexValue (rows k) (word (rowCode (params R k)) i) = i.val := by
  have hrow := M6HonestQPTAddrWord.rowIndex_exact (params R k) i
  rw [← hrow, M6HonestQPTAddrWord.index_exact]
  have hv : ((params R k).rowEnum i).val = i.val := rfl
  have hj := ((params R k).rowEnum i).isLt
  rw [hv] at hj
  have hfit := hj.trans_le (Nat.le_pow_clog Nat.one_lt_two (Fintype.card (params R k).Row))
  unfold indexValue
  rw [hv, ofBits_ofFn, ← BitString.toNat_equivBitVec_eq_equivFin,
    ← BitCode.bitsVal, BitCode.bitsVal_natBits, Nat.mod_eq_of_lt hfit,
    Nat.min_eq_right i.isLt.le]

def columnProgram : Program (ℕ × Three) Word (encProd encUnary encThree) encBits where
  run x := [Coeff.checkBit (fun k => Check.size (rows k) (checks k))
    (x.1,x.2.1,indexValue (checks x.1) x.2.2.1,indexValue (rows x.1) x.2.2.2)]
  ppt := by
    have hk := ComputableInPolyTime.fst encUnary encThree
    have hs := ComputableInPolyTime.snd encUnary encThree
    have hw : ComputableInPolyTime (fun k => Check.size (rows k) (checks k)) encUnary encUnary :=
      unary_add' (unary_add' rows_ppt checks_ppt) (const 1)
    have hj := indexValue_ppt (checks_ppt.comp hk) hs.snd'.fst'
    have hi := indexValue_ppt (rows_ppt.comp hk) hs.snd'.snd'
    exact bitsCons ((Coeff.checkBit_ppt hw).comp (hk.prod (hs.fst'.prod (hj.prod hi)))) (const [])

def outRowProgram : Program (ℕ × Three) Word (encProd encUnary encThree) encBits where
  run x := [Coeff.outputBit n
    (x.1,x.2.1,indexValue (n x.1) x.2.2.1,indexValue (rows x.1) x.2.2.2)]
  ppt := by
    have hk := ComputableInPolyTime.fst encUnary encThree
    have hs := ComputableInPolyTime.snd encUnary encThree
    have hj := indexValue_ppt (n_ppt.comp hk) hs.snd'.fst'
    have hi := indexValue_ppt (rows_ppt.comp hk) hs.snd'.snd'
    exact bitsCons ((Coeff.outputBit_ppt n_ppt).comp (hk.prod (hs.fst'.prod (hj.prod hi)))) (const [])

private theorem branchWord (b : ZMod 2) : word zmod2Code b = [branchBit b] := by
  fin_cases b <;> rfl

def crypto : Crypto (params Regev.scheme) (D Regev.scheme) (T Regev.scheme) where
  keyOut := prefixProgram keySize keySize_ppt
  keyOut_exact k x := prefix_bits (w := answers k) (by unfold answers; omega) x
  padOut := prefixProgram n n_ppt
  padOut_exact k x := prefix_bits (w := answers k) (by unfold answers; omega) x
  bitOut := prefixProgram (fun _ => 1) (const 1)
  bitOut_exact k x := prefix_extended bitCode (answers k) (by change 1 ≤ _; unfold answers; omega) x
  msgOut := prefixProgram n n_ppt
  msgOut_exact k x := prefix_bits (w := answers k) (by unfold answers; omega) x
  pubKey := keyProgram
  pubKey_exact := keyProgram_exact
  encrypt := encProgram
  encrypt_exact := encProgram_exact
  decrypt := decProgram
  decrypt_exact := decProgram_exact
  format := ⟨fun _ => true, const true⟩
  format_exact _ _ := rfl
  column := columnProgram
  column_exact k c j r := by
    change Check.Seed (rows k) (checks k) at c
    change Fin (checks k) at j
    change Fin (rows k) at r
    change [Coeff.checkBit (fun k => Check.size (rows k) (checks k))
      (k, List.ofFn (bitVecEquiv (answers k)
        (extend (gridCode (checks k) (Check.size (rows k) (checks k))) (answers k) c)),
        indexValue (checks k) (word (checkCode k) j),indexValue (rows k) (word (rowCode (params Regev.scheme k)) r))] =
      word zmod2Code (FS.Growing38.column k c j r)
    have hj : indexValue (checks k) (word (checkCode k) j) = j.val :=
      indexValue_fin _ _ (Nat.le_pow_clog Nat.one_lt_two _) j
    rw [indexValue_row, hj, Coeff.encodedCheck c j r (by unfold answers; omega), branchWord]
  outRow := outRowProgram
  outRow_exact k s j r := by
    change Matrix.Seed (n k) k at s
    change Fin (n k) at j
    change Fin (rows k) at r
    change [Coeff.outputBit n (k,List.ofFn ((gridCode (n k) k).enc s),
      indexValue (n k) (word (outIxCode (params Regev.scheme k)) j),
      indexValue (rows k) (word (rowCode (params Regev.scheme k)) r))] =
      word zmod2Code (FS.Growing38.outRow k s j r)
    have hj : indexValue (n k) (word (outIxCode (params Regev.scheme k)) j) = j.val :=
      indexValue_fin _ _ (Nat.le_pow_clog Nat.one_lt_two _) j
    rw [indexValue_row, hj, Coeff.encodedOutput s j r, branchWord]
  tweak := ⟨Coeff.tweakWord tail, Coeff.tweakWord_ppt tail_ppt⟩
  tweak_exact k v := Coeff.encodedTweak (W := answers k) v (by unfold answers; omega)

end EchoOT.BatchOT.Global.M7Field
