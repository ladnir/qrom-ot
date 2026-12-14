import QromOT.Efficiency.Oracle.Gate.Uniform
import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic

/-! # A placed clean circuit restores the private scratch register -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedGate

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum Matrix
open scoped Kronecker

variable {a b n m s : ℕ}

private theorem place_column {r : ℕ} (e : Fin r ↪ Fin m) (G : Gate r)
    (x z : Fin m → Bool)
    (he : ∀ j, (¬ ∃ i, e i = j) → z j = x j)
    (hg : ∀ u, (G : Matrix _ _ ℂ) u (x ∘ e) = if u = z ∘ e then 1 else 0) (y : Fin m → Bool) :
    (place e G : Matrix _ _ ℂ) y x = if y = z then 1 else 0 := by
  rw [place_apply,hg]
  split
  next h =>
    have hi : y ∘ e = z ∘ e ↔ y = z := by
      constructor
      · intro hy
        funext j
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i,rfl⟩ := hj
          exact congrFun hy i
        · exact (h j hj).trans (he j hj).symm
      · rintro rfl
        rfl
    simp only [hi]
  next h =>
    rw [ite_eq_right (by rintro rfl; contradiction)]

theorem clean_column {f : (Fin a → Bool) → Fin b → Bool} {gs : List GateCode}
    (h : CleanXor.Implements n gs f)
    (w : Fin (a+b) ↪ Fin m) (v : Fin (a+n+b) ↪ Fin m)
    (input : ∀ i : Fin a, v ((i.castAdd n).castAdd b) = w (i.castAdd b))
    (output : ∀ i : Fin b, v (Fin.natAdd (a+n) i) = w (Fin.natAdd a i))
    (x : Fin m → Bool) (clean : ∀ i : Fin n, x (v ((Fin.natAdd a i).castAdd b)) = false)
    (y : Fin m → Bool) :
    (place v (Circuit.ofCodes (a+n+b) gs).matrix : Matrix _ _ ℂ) y x =
      (place w (xorGate f) : Matrix _ _ ℂ) y x := by
  let z := (splitEquiv w).symm (xorPerm f (x ∘ w), (splitEquiv w x).2)
  have hw : ∀ j, (¬ ∃ i, w i = j) → z j = x j :=
    fun j hj => splitEquiv_symm_apply_of_not w _ _ j hj
  have hz : z ∘ w = xorPerm f (x ∘ w) := funext fun i => splitEquiv_symm_apply_wire w _ _ i
  have sub (i : Fin (a+b)) : ∃ j, v j = w i := by
    cases i using Fin.addCases with
    | left i => exact ⟨_,input i⟩
    | right i => exact ⟨_,output i⟩
  have hv : ∀ j, (¬ ∃ i, v i = j) → z j = x j := by
    intro j hj
    apply hw j
    rintro ⟨i,rfl⟩
    exact hj (sub i)
  have wz (i : Fin n) : z (v ((Fin.natAdd a i).castAdd b)) = false := by
    rw [hw _ ?_, clean]
    rintro ⟨j,hj⟩
    cases j using Fin.addCases with
    | left j => rw [← input] at hj; have hval := congrArg Fin.val (v.injective hj); simp only [Fin.val_castAdd,Fin.val_natAdd] at hval; omega
    | right j => rw [← output] at hj; have hval := congrArg Fin.val (v.injective hj); simp only [Fin.val_castAdd,Fin.val_natAdd] at hval; omega
  have unpack (t : Fin m → Bool)
      (ht : ∀ i : Fin n, t (v ((Fin.natAdd a i).castAdd b)) = false) :
      t ∘ v = CleanXor.frame n (BitString.fstBits (t ∘ w)) (BitString.sndBits (t ∘ w)) := by
    funext j
    cases j using Fin.addCases with
    | left j =>
      cases j using Fin.addCases <;> simp [CleanXor.frame, input, ht]
    | right j => simp [CleanXor.frame, output]
  rw [place_column w _ x z hw (fun u => by rw [xorGate_apply, hz])]
  apply place_column v _ x z hv
  intro u
  rw [← Circuit.eval_ket_apply, unpack x clean, unpack z wz, hz,
    Circuit.eval_ofCodes_ket h.1, h.2, fstBits_xorPerm, sndBits_xorPerm]
  simp [ket]
  rfl


variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

theorem evolve_on_clean (t : DeviceState m Ref Unit) (U V : Gate (m+s))
    (h : ∀ (y : Fin (m+s) → Bool) (x : Fin m → Bool), U.val y (zeroIndex s x) = V.val y (zeroIndex s x)) :
    (zeroExtend t s).evolve U = (zeroExtend t s).evolve V := by
  let pad : (Fin m → Bool) × Ref → (Fin (m+s) → Bool) × Ref := Prod.map (zeroIndex s) id
  have hc : (U.val ⊗ₖ (1 : Matrix Ref Ref ℂ)) * embedMatrix pad =
      (V.val ⊗ₖ (1 : Matrix Ref Ref ℂ)) * embedMatrix pad := by
    ext y x
    simp [Matrix.mul_apply,embedMatrix,pad,h]
  apply DeviceState.ext
  · rw [DeviceState.evolve_density, DeviceState.evolve_density]
    change densityConj _ (densityConj (embedMatrix pad) t.density) =
      densityConj _ (densityConj (embedMatrix pad) t.density)
    rw [← densityConj_mul, ← densityConj_mul, hc]
  · rfl

/-- Repeated calls may reuse the same clean space. This is an equality of
joint mixed states including an arbitrary untouched reference. -/
theorem clean_evolve {f : (Fin a → Bool) → Fin b → Bool} {gs : List GateCode}
    (h : CleanXor.Implements n gs f) (w : Fin (a+b) ↪ Fin m) (v : Fin (a+n+b) ↪ Fin (m+s))
    (input : ∀ i : Fin a, v ((i.castAdd n).castAdd b) = (w (i.castAdd b)).castAdd s)
    (output : ∀ i : Fin b, v (Fin.natAdd (a+n) i) = (w (Fin.natAdd a i)).castAdd s)
    (work : ∀ i : Fin n, m ≤ (v ((Fin.natAdd a i).castAdd b)).val)
    (t : DeviceState m Ref Unit) :
    (zeroExtend t s).evolve (place v (Circuit.ofCodes (a+n+b) gs).matrix) =
      zeroExtend (t.evolve (place w (xorGate f))) s := by
  rw [zeroExtend_evolve_place]
  apply evolve_on_clean
  intro y x
  refine clean_column h _ v input output _ ?_ y
  intro i
  have aux (j : Fin (m+s)) (hj : m ≤ j.val) : zeroIndex s x j = false := by
    cases j using Fin.addCases with
    | left j => exact False.elim (Nat.not_le.mpr j.isLt hj)
    | right j => simp [zeroIndex]
  exact aux _ (work i)


/-- Lending the two visible registers to the hosted device takes precisely
the oracle step and leaves all private work qubits available for reuse. -/
theorem run_lent {W : Type} [Wires W] {f : (Fin a → Bool) → Fin b → Bool}
    {gs : List GateCode} (h : CleanXor.Implements n gs f) (hn : n ≤ s)
    (e : Fin (a+b) ↪ W) (t : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (W ⊕ Fin s))
      (ProbOracleComp.simulate (wireMap (resolve e))
        (issueCodes (wires (a := a) (b := b) hn) (phase gs))) (zeroExtend t s) =
    pure ((),zeroExtend (t.evolve (place (e.trans Wires.equiv.toEmbedding) (xorGate f))) s) := by
  rw [run_issueCodes, phase, Circuit.ofPhaseCodes_map]
  congr 2
  apply clean_evolve h
  · intro i
    have he : wires (a := a) (b := b) hn ((i.castAdd n).castAdd b) = .inr (i.castAdd b) := by
      change (if h : i.val < a then _ else _) = _
      rw [dite_eq_left i.isLt]
      rfl
    rw [Function.Embedding.trans_apply, he]
    rfl
  · intro i
    have he : wires (a := a) (b := b) hn (Fin.natAdd (a+n) i) = .inr (Fin.natAdd a i) := by
      change (if h : a+n+i.val < a then _ else if h' : a+n+i.val < a+n then _ else _) = _
      rw [dite_eq_right (by omega),dite_eq_right (by omega)]
      congr 1
      apply Fin.ext
      simp
      omega
    rw [Function.Embedding.trans_apply, he]
    rfl
  · intro i
    have he : wires (a := a) (b := b) hn ((Fin.natAdd a i).castAdd b) =
        .inl (Fin.castLE hn i) := by
      change (if h : a+i.val < a then _ else if h' : a+i.val < a+n then _ else _) = _
      rw [dite_eq_right (by omega),dite_eq_left (by omega)]
      congr 1
      apply Fin.ext
      simp
    rw [Function.Embedding.trans_apply, he]
    exact Nat.le_add_right _ _

end QromOT.BatchOT.Global.CertifiedGate
