module

public import QromOT.Protocol.FiatShamir

public import QromOT.Concrete.Compact.Instance
public import QromOT.Concrete.Compact.BCH
public import QromOT.Algebra.Separation

/-! # The 3,200-check Fiat-Shamir batch

The two instances share a Gray-code check grid. The public first-packet and challenge
hashes are separate tables of a single session. The flight equations below hold for every
table, including transcripts chosen adaptively. The separation lemma instead averages over
fresh check words and tags for a fixed pair of label vectors.
-/

@[expose] public noncomputable section
namespace QromOT.BatchOT.FS
open Field64 Finset

abbrev Words := Fin 3200 → Fin 64 → ZMod 2

def point (j : Fin 3200) : F64 :=
  ofBits (fun i => if (gray j).testBit i then 1 else 0)

theorem grayBound (j : Fin 3200) : gray j < 2^12 :=
  Nat.xor_lt_two_pow (by omega) (by omega)

theorem point_injective : Function.Injective point := by
  intro a b h
  have h1 := ofBits.injective h
  apply Fin.ext
  apply gray_injective
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · have hh := congrFun h1 ⟨i,hi⟩
    simp only at hh
    revert hh
    cases (gray a).testBit i <;> cases (gray b).testBit i <;> decide
  · have le : 2 ^ 12 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (grayBound a) le),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (grayBound b) le)]

def column (g : Words) := Separation.col pack169 point (fun j => ofBits (g j))

def encWords : Words → BitVec (3200*64) :=
  Instance.encodeBy _ 1 finProdFinEquiv fun v x => (v x.1 x.2).val

theorem encWords_inj : Function.Injective encWords := by
  refine Instance.encodeBy_injective _ (by norm_num) (by norm_num) _ (fun _ _ =>
    Instance.val_lt_two_pow_1 _) ?_
  intro v v' h
  funext j i
  exact ZMod.val_injective _ (congrFun h (j,i))

def extend {w : ℕ} (a : BitVec w) : BitVec (3200*64) := BitVec.ofNat _ a.toNat
theorem extend_inj {w : ℕ} (hw : w ≤ 3200*64) : Function.Injective (extend (w:=w)) := by
  intro a b h
  have ha := lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  have hb := lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
  apply BitVec.eq_of_toNat_eq
  simpa only [extend, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat h

/-- Change only the grid, its oracle result and the width of the coherent answer register. -/
def withGrid (P : Params) (hw : P.w ≤ 3200*64)
    (cols : Words → Fin 3200 → P.Row → ZMod 2) : Params :=
  { P with
    checkCode := Cslib.Crypto.Protocols.UC.Quantum.BitCode.fin 3200 12 (by decide),
    Check := Fin 3200, checkFintype := inferInstance, checkDecEq := inferInstance,
    CheckVal := Words, checkValFintype := inferInstance, column := cols, w := 3200*64
    encCheck := encWords, encCheck_injective := encWords_inj
    encRowPub := extend ∘ P.encRowPub, encRowPub_injective := (extend_inj hw).comp P.encRowPub_injective
    encShared := extend ∘ P.encShared, encShared_injective := (extend_inj hw).comp P.encShared_injective
    encKey := extend ∘ P.encKey, encKey_injective := (extend_inj hw).comp P.encKey_injective
    encPad := extend ∘ P.encPad, encPad_injective := (extend_inj hw).comp P.encPad_injective
    encTweak := extend ∘ P.encTweak, encTweak_injective := (extend_inj hw).comp P.encTweak_injective
    encBit := extend ∘ P.encBit, encBit_injective := (extend_inj hw).comp P.encBit_injective
    encMsg := extend ∘ P.encMsg, encMsg_injective := (extend_inj hw).comp P.encMsg_injective
  }

def reference := withGrid Instance.batch169 (by decide) column
def compact := withGrid (Soft169.batchWith Soft169.BCH.encode Soft169.BCH.decode) (by decide) column

open scoped Classical in
/-- Fixed-body bad-coin bound. The sender may choose its tags after the seed. -/
theorem fixedBody (c D : Fin 169 → Label) :
    (univ.filter fun ω : Separation.Coins F64 Label 3200 =>
      ∃ b b', NeedsSeparation pi0 D b b' ∧
        ¬ Separated pi0 (Separation.col pack169 point ω.1) ω.2 c D b b').card * 8^(3200 - 2*(3-1)) ≤
      Nat.choose (2^Fintype.card (Fin 169)) 2 * 7^(3200 - 2*(3-1)) * Fintype.card (Separation.Coins F64 Label 3200) := by
  exact Separation.all_pairs_separated pi0 pack169 point c D pack169_injective point_injective

/-- Exact arithmetic for the fixed effective-label experiment at 3,200 checks. -/
theorem separationNumerator :
    2^278 * (Nat.choose (2^169) 2 * 7^3196) < 8^3196 := by
  rw [Profile.choose_two_pow_169]
  decide +kernel

end QromOT.BatchOT.FS
