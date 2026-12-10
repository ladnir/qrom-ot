module

public import EchoOT.NativeImplementationSimulator
public import EchoOT.NativeImplementationBatchState
import Mathlib.Data.List.GetD

/-!
# Fair coins on fresh native wires

Every branch carries the same live quantum state, and each fresh bit
multiplies its amplitude by the Hadamard coefficient.
-/

public section

namespace EchoOT.NativeImplementation

open LocalUC Cslib.Quantum Turing.MultiTapeTM

@[expose] def hadamardCodes {width : ℕ} (js : List (Fin width)) : List GateCode :=
  js.map fun j => (true,j.val,[])

noncomputable def fairExpansion {m w : ℕ} (E : Fin m ↪ Fin w) (ψ : Qubits m)
    (x : Fin w → Bool) : List (Fin w) → Qubits w
  | [] => embedState E x ψ
  | j :: js => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (fairExpansion E ψ (Function.update x j false) js +
        fairExpansion E ψ (Function.update x j true) js)

set_option maxHeartbeats 800000 in
theorem fairExpansion_native {m w : ℕ} (E : Fin m ↪ Fin w) (ψ : Qubits m)
    (x : Fin w → Bool) (js : List (Fin w)) (distinct : js.Nodup)
    (outside : ∀ j ∈ js, ∀ i, E i ≠ j) (clean : ∀ j ∈ js, x j = false) :
    (Circuit.ofCodes w (hadamardCodes js)).eval (embedState E x ψ) =
      fairExpansion E ψ x js := by
  induction js generalizing x with
  | nil => simp [hadamardCodes, fairExpansion, Circuit.ofCodes_nil, Circuit.eval_nil]
  | cons j js ih =>
    have jmem : j ∈ j :: js := List.mem_cons_self
    have tail := (List.nodup_cons.mp distinct).2
    have notTail := (List.nodup_cons.mp distinct).1
    have updated (b : Bool) (k : Fin w) (hk : k ∈ js) : Function.update x j b k = false := by
      rw [Function.update_of_ne (show k ≠ j by rintro rfl; exact notTail hk)]
      exact clean k (List.mem_cons_of_mem _ hk)
    have applyTail (b : Bool) := ih (Function.update x j b) tail
      (fun k hk => outside k (List.mem_cons_of_mem _ hk)) (updated b)
    have head : hadamardCodes (j :: js) = [(true,j.val,[])] ++ hadamardCodes js := rfl
    rw [head]
    rw [Circuit.ofCodes_append, Circuit.eval_append,
      hadamard_embed_off E j (outside j jmem), fairExpansion]
    simp only [clean j jmem, Bool.false_and, Bool.false_eq_true, ite_false, one_mul,
      Fintype.sum_bool, map_add, map_smul, applyTail, smul_add]
    exact add_comm _ _

theorem SimulatorLayout.coinInput_clean {O : Oracle} {A : Controller O} {cap : ℕ → ℕ}
    {prep post : WordRoutine} {P : prep.Block} {Q : post.Block}
    (L : SimulatorLayout A cap prep post P Q) (n : ℕ) (word : Word)
    (s : OracleInputSize) (size : s = ⟨n,word.length⟩)
    (j : Fin (L.width s)) (fresh : L.coinStart s ≤ j.val) :
    inputState (L.width s) (encPair encUnary encBits (n,word)) j = false := by
  subst s
  have coins := L.coinFresh ⟨n,word.length⟩
  have frameLength : (encPair encUnary encBits (n,word)).length = 2*n+1+word.length := by
    simp [encUnary_apply, encBits_apply, Nat.mul_comm]
  have earlier : (encPair encUnary encBits (n,word)).length ≤ j.val := by
    rw [frameLength]
    exact (Nat.le_add_right ..).trans (coins.trans fresh)
  change (encPair encUnary encBits (n,word)).getD j.val false = false
  exact List.getD_eq_default _ _ earlier

theorem SimulatorLayout.coinCodes_runs {O : Oracle} {A : Controller O} {cap : ℕ → ℕ}
    {prep post : WordRoutine} {P : prep.Block} {Q : post.Block}
    (L : SimulatorLayout A cap prep post P Q) (n : ℕ) (word : Word) (ψ : Qubits (L.workspace n)) :
    let s : OracleInputSize := ⟨n,word.length⟩
    let range := (List.finRange (L.coinCount n)).map fun j =>
      (⟨L.coinStart s+j.val, by
        exact (Nat.add_lt_add_left j.isLt _).trans_le (L.coinFits s)⟩ : Fin (L.width s))
    let init := blockEmb (2*n+1+word.length) (L.inputFits s)
    let basis := inputState (L.width s) (encPair encUnary encBits (n,word))
    (Circuit.ofCodes (L.width s) (L.coinCodes s)).eval (L.preparationFamily.initialState n word ψ) =
      fairExpansion init ψ basis range := by
  dsimp only
  let s : OracleInputSize := ⟨n,word.length⟩
  let wire (j : Fin (L.coinCount n)) : Fin (L.width s) :=
    ⟨L.coinStart s+j.val, (Nat.add_lt_add_left j.isLt _).trans_le (L.coinFits s)⟩
  let range := (List.finRange (L.coinCount n)).map wire
  have wires : L.coinCodes s = hadamardCodes range := by
    apply List.ext_getElem
    · simp [SimulatorLayout.coinCodes, hadamardCodes, range, s]
    · intro i hi hj
      simp [SimulatorLayout.coinCodes, hadamardCodes, range, wire]
  rw [L.preparationFamily.initialState_apply, wires]
  apply fairExpansion_native
  · exact (List.nodup_finRange _).map (fun i j h => Fin.ext (by
      have eq := congrArg Fin.val h
      change L.coinStart s+i.val = L.coinStart s+j.val at eq
      omega))
  · intro j hj i eq
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
    have both := congrArg Fin.val eq
    have fresh := L.coinFresh s
    simp only [s, wire, blockEmb_apply_val] at both fresh
    have bound := i.isLt
    omega
  · intro j hj
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
    exact L.coinInput_clean n word s rfl _ (Nat.le_add_right ..)

end EchoOT.NativeImplementation
