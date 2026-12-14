import QromOT.Efficiency.Oracle.Hash.Binary
import CslibFrontier.Foundations.FieldTheory.Finite.HornerCoordinates
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.PolyTime

namespace QromOT.BatchOT.CertifiedHash
open Cslib Cslib.BinaryField
open Turing.MultiTapeTM ComputableInPolyTime

private def hornerStep (p : List (List (List Bool)) × List Bool) (acc c : List Bool) :
    List Bool :=
  BitString.listXor p.1.length [c, fieldMul p.1 acc p.2]

/-- Evaluate high-to-low coefficients in one pass, with one field-word accumulator. -/
def evalWord (table : List (List (List Bool))) (x : List Bool)
    (coefficients : List (List Bool)) : List Bool :=
  coefficients.foldl (hornerStep (table, x)) []

private theorem polyTime_hornerStep :
    ComputableInPolyTime
      (fun p : ((List (List (List Bool)) × List Bool) × List Bool) × List Bool =>
        hornerStep p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encTable encBits) encBits) encBits) encBits := by
  have hmul : ComputableInPolyTime
      (fun p : ((List (List (List Bool)) × List Bool) × List Bool) × List Bool =>
        fieldMul p.1.1.1 p.1.2 p.1.1.2)
      (encProd (encProd (encProd encTable encBits) encBits) encBits) encBits :=
    computableInPolyTime_fieldMul' (by polytime) (by polytime) (by polytime)
  unfold hornerStep
  polytime

set_option maxHeartbeats 2000000 in
theorem polyTime_evalWord {A : Type} {input : A ↪ List Bool}
    {table : A → List (List (List Bool))} {x : A → List Bool}
    {coefficients : A → List (List Bool)}
    (ht : ComputableInPolyTime table input encTable)
    (hx : ComputableInPolyTime x input encBits)
    (hc : ComputableInPolyTime coefficients input (encList encBits)) :
    ComputableInPolyTime (fun a => evalWord (table a) (x a) (coefficients a)) input encBits := by
  unfold evalWord
  have hwidth := (length_list (encList encBits)).comp ht
  have hinit : ComputableInPolyTime (fun _ : A => ([] : List Bool)) input encBits := ComputableInPolyTime.const []
  have hsize : PolyBounded (fun a => (input a).length) (fun a => (table a).length) := by
    simpa only [Function.comp_apply, encUnary_apply, List.length_replicate] using hwidth.polyBounded_length
  have hb (a : A) (word : List Bool) (hword : word.length ≤ (table a).length) :
      (encBits word).length ≤ (table a).length := by simpa only [encBits_apply] using hword
  have hs (a : A) (acc c : List Bool) :
      (hornerStep (table a, x a) acc c).length ≤ (table a).length :=
    (BitString.length_listXor _ _).le
  exact foldlWith_inv (encA := encBits) (encB := encBits)
    (encP := encProd encTable encBits) (encL := encList encBits) (step := hornerStep) (ht.prod hx) hc hinit polyTime_hornerStep
    (fun a word => word.length ≤ (table a).length) (fun _ => Nat.zero_le _)
    (fun a acc c _ _ => hs a acc c) hsize hb

/-- A width-plus-one modulus word suffices as classical advice. The table is
constructed by the uniform evaluator using the supplied word. -/
def evalWithModulus (g x : List Bool) (coefficients : List (List Bool)) : List Bool :=
  evalWord (powerMulTable g) x coefficients

theorem polyTime_evalWithModulus {A : Type} {input : A ↪ List Bool}
    {g x : A → List Bool} {coefficients : A → List (List Bool)}
    (hg : ComputableInPolyTime g input encBits)
    (hx : ComputableInPolyTime x input encBits)
    (hc : ComputableInPolyTime coefficients input (encList encBits)) :
    ComputableInPolyTime (fun a => evalWithModulus (g a) (x a) (coefficients a))
      input encBits :=
  polyTime_evalWord (computableInPolyTime_powerMulTable.comp hg) hx hc

theorem evalWord_eq_hornerBits (table : List (List (List Bool))) (x : List Bool)
    {k : ℕ} (c : Fin k → List Bool) :
    evalWord table x (List.ofFn c).reverse =
      hornerBits table.length (fieldMul table) x c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ, List.reverse_cons, hornerBits_succ]
    unfold evalWord at *
    rw [List.foldl_append, ih]
    rfl

/-- An explicit correct multiplication table evaluates the exact field polynomial. -/
theorem evalWord_field {w k : ℕ} (hw : w ≠ 0) {table : List (List (List Bool))}
    (ht : IsMulTable (basis hw) table) (x : BinaryField w) (c : Fin k → BinaryField w) :
    fieldOfBits (basis hw) (evalWord table (List.ofFn (equivBits hw x))
      (List.ofFn fun i => List.ofFn (equivBits hw (c i))).reverse) =
      Cslib.Probability.polynomialHash c x := by
  rw [evalWord_eq_hornerBits, ht.1, fieldOfBits_hornerBits _ (fieldOfBits_fieldMul ht)]
  simp only [fieldOfBits_ofFn, AddEquiv.symm_apply_apply, Probability.polynomialHash]

/-- The seed can stay in coordinates throughout the computation. This reads the bits
in the balanced prefix; missing bits for the zero polynomial are zero. -/
theorem binary_hash_eq_word {X Y : Type} {a b w k : ℕ}
    (hw : w ≠ 0) (ha : a ≤ w) (hb : b ≤ w)
    (x : X ↪ BitString a) (y : BitString b ≃ Y)
    {table : List (List (List Bool))} (ht : IsMulTable (basis hw) table)
    (c : Fin k → BinaryField w) (address : X) :
    (binary hw ha hb x y).hash (fun _ => c) address =
      y (fun j => (evalWord table (List.ofFn fun i : Fin w =>
        if hi : i.val < a then x address ⟨i.val, hi⟩ else false)
        (List.ofFn fun i => List.ofFn (equivBits hw (c i))).reverse).getD j false) := by
  unfold FS.Seeded.PolyHash.hash
  change y (fun j => equivBits hw (Cslib.Probability.polynomialHash c
    (BinaryField.embed hw ha (x address))) (Fin.castLE hb j)) = _
  have h := evalWord_field hw ht (BinaryField.embed hw ha (x address)) c
  rw [← h]
  congr 1
  funext j
  rw [equivBits_fieldOfBits]
  simp [BinaryField.embed_apply]

/-- Canonical modulus advice yields the precise typed hash used in the seeded games. -/
theorem binary_hash_eq_modulus {X Y : Type} {a b w k : ℕ}
    (hw : w ≠ 0) (ha : a ≤ w) (hb : b ≤ w)
    (x : X ↪ BitString a) (y : BitString b ≃ Y)
    (c : Fin k → BinaryField w) (address : X) :
    (binary hw ha hb x y).hash (fun _ => c) address =
      y (fun j => (evalWithModulus (modulusBits w) (List.ofFn fun i : Fin w =>
        if hi : i.val < a then x address ⟨i.val, hi⟩ else false)
        (List.ofFn fun i => List.ofFn (equivBits hw (c i))).reverse).getD j false) :=
  binary_hash_eq_word hw ha hb x y (isMulTable_fieldTable hw) c address

end QromOT.BatchOT.CertifiedHash
