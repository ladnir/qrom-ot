import QromOT.Efficiency.Sender.OneRow
import CslibFrontier.Crypto.Computational.LWE.QuantumAdvice

/-! Efficient insertion of one ordinary LWE sample in a fixed row context. -/
noncomputable section
namespace QromOT.BatchOT.Global.CertifiedSender

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CorruptSender
open Turing.MultiTapeTM ComputableInPolyTime

private theorem set_flatten {X : Type} (rows : List (List X)) (i : ℕ)
    (x : List X) (hi : i < rows.length) :
    (rows.set i x).flatten = (rows.take i).flatten ++ x ++ (rows.drop (i+1)).flatten := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp [List.set, ih i hi, List.append_assoc]

private theorem rows_update {X Y : Type} {r : ℕ} (word : X → List Y)
    (tuple : Fin r → X) (i : Fin r) (x : X) :
    List.ofFn (word ∘ Function.update tuple i x) =
      (List.ofFn (word ∘ tuple)).set i.val (word x) := by
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    rw [List.getElem_ofFn, List.getElem_set, List.getElem_ofFn]
    have hjr : j < r := by simpa using hj
    by_cases hji : i.val = j
    · have he : i = (⟨j,hjr⟩ : Fin r) := Fin.ext hji
      simp [he]
    · have he : (⟨j,hjr⟩ : Fin r) ≠ i := fun h => hji (congrArg Fin.val h).symm
      simp [hji, he]

private theorem rows_length {X : Type} {r : ℕ} (word : X → List Bool) (tuple : Fin r → X)
    (bits : ℕ) (h : ∀ x, (word x).length = bits) :
    (List.ofFn (word ∘ tuple)).flatten.length = r * bits := by
  simp [List.length_flatten, List.map_ofFn, Function.comp_def, h]

/-- A reply formatted as consecutive fixed-width rows. Only the conversion
of the independent matrix into one row is computed at runtime. -/
theorem efficient_matrixView {F : ℕ → Params} {rows bits n m w : ℕ → ℕ}
    (rowIndex : ∀ k, (F k).Row ≃ Fin (rows k))
    (word : ∀ k, Row (F k) → List Bool)
    (wordLength : ∀ k x, (word k x).length = bits k)
    (hrows : PolynomiallyBounded rows) (hbits : PolynomiallyBounded bits)
    (codec : ∀ k, Row (F k) ≃ Matrix (Fin (m k)) (Fin (n k+1)) (ZMod (2 ^ w k)))
    (encodeMatrixRow : ℕ × List Bool → List Bool)
    (efficientRow : ComputableInPolyTime encodeMatrixRow (encProd encUnary encBits) encBits)
    (matrixRow : ∀ k M, encodeMatrixRow (k, Matrix.toBinary M) = word k ((codec k).symm M))
    (port : DepWordInterface (fun k (_ : Sender.KeyQ) => Sender.KeySpec (F k) .challenge))
    (reply : ∀ k i x, port.reply k i x =
      (List.ofFn fun j => word k (x ((rowIndex k).symm j))).flatten)
    (context : ∀ k, (F k).Row × ((F k).Row → Row (F k))) :
    HasPolyTimeView (fun _ => Matrix.toBinary) port
      (fun k M => matrixView (codec k) (context k) M) := by
  let base (k : ℕ) := List.ofFn (fun j => word k ((context k).2 ((rowIndex k).symm j)))
  let idx (k : ℕ) := (rowIndex k (context k).1).val
  let advice (k : ℕ) := ((base k).take (idx k) |>.flatten, (base k).drop (idx k + 1) |>.flatten)
  let run (x : ℕ × (List Bool × List Bool) × List Bool) :=
    x.2.1.1 ++ encodeMatrixRow (x.1,x.2.2) ++ x.2.1.2
  have hrun : ComputableInPolyTime run (encProd encUnary (encProd (encProd encBits encBits) encBits)) encBits := by
    let e := encProd encUnary (encProd (encProd encBits encBits) encBits)
    have x := id' (encIn := e)
    exact bitsAppend (bitsAppend x.snd'.fst'.fst' (efficientRow.comp (x.fst'.prod x.snd'.snd')))
      x.snd'.fst'.snd'
  have applyRow (k : ℕ) (x : Row (F k)) :
      (List.ofFn fun j => word k ((Function.update (context k).2 (context k).1 x)
        ((rowIndex k).symm j))).flatten =
      (advice k).1 ++ word k x ++ (advice k).2 := by
    have he : (fun j => word k ((Function.update (context k).2 (context k).1 x)
        ((rowIndex k).symm j))) = word k ∘ Function.update
          ((context k).2 ∘ (rowIndex k).symm) (rowIndex k (context k).1) x := by
      funext j
      by_cases hj : j = rowIndex k (context k).1
      · subst j
        simp
      · have hi : (rowIndex k).symm j ≠ (context k).1 := fun h => hj (by
          rw [← h, Equiv.apply_symm_apply])
        simp [Function.comp_def, Function.update_of_ne hi, Function.update_of_ne hj]
    rw [he, rows_update, set_flatten]
    · rfl
    · simp only [List.length_ofFn]
      exact (rowIndex k (context k).1).isLt
  refine ⟨List Bool × List Bool, encProd encBits encBits, advice, run, ?_, hrun, ?_⟩
  · have hprod := hrows.mul hbits
    refine ((((PolynomiallyBounded.const 2).mul hprod).add
      (PolynomiallyBounded.const 1)).add hprod).mono_of_le fun k => ?_
    have hp := congrArg List.length (applyRow k ((context k).2 (context k).1))
    change (List.ofFn (word k ∘ (Function.update (context k).2 (context k).1
      ((context k).2 (context k).1) ∘ (rowIndex k).symm))).flatten.length = _ at hp
    rw [rows_length _ _ _ (wordLength k)] at hp
    simp only [List.length_append, wordLength] at hp
    rw [length_encProd]
    simp only [encBits_apply]
    omega
  · intro k i M
    rw [reply]
    unfold matrixView run
    rw [matrixRow]
    exact applyRow k _

end QromOT.BatchOT.Global.CertifiedSender
