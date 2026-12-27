import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Foundations.Data.BitString.List

/-! # Placing a Bennett XOR family in the oracle's register order

Bennett compilation places the answer before scratch. The oracle host lends its
address and answer around a private scratch block. Relabel the operands at code
generation time. The gate list keeps its length and the caller need not shuffle wires.
-/

namespace QromOT.CleanXor

open Cslib Cslib.Quantum GateCode Turing.MultiTapeTM

variable {n m s : ℕ}

/-- The private work qubits are initially zero. The answer can be arbitrary. -/
def frame (s : ℕ) (x : Fin n → Bool) (y : Fin m → Bool) : Fin (n + s + m) → Bool :=
  Fin.append (Fin.append x (fun _ : Fin s => false)) y

/-- Exact classical action suffices because the gates permute basis vectors with no phases. -/
def Implements (s : ℕ) (gs : List GateCode) (f : (Fin n → Bool) → Fin m → Bool) : Prop :=
  IsClassical (n + s + m) gs ∧ ∀ x y,
    classicalRun gs (frame s x y) = frame s x (fun j => y j ^^ f x j)

private def slot (n m s i : ℕ) :=
  if i < n then i else if i < n + m then i + s else i - m

private def order (n m s : ℕ) : Fin (n + m + s) ↪ Fin (n + s + m) where
  toFun i := ⟨slot n m s i, by unfold slot; split_ifs <;> omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    change slot n m s i = slot n m s j at he
    unfold slot at he
    split_ifs at he <;> omega

private theorem pack (x : Fin n → Bool) (y : Fin m → Bool) :
    frame s x y ∘ order n m s = inputState (n + m + s) (List.ofFn x ++ List.ofFn y) := by
  have h : inputState (n + m + s) (List.ofFn x ++ List.ofFn y) =
      Fin.append (Fin.append x y) (fun _ : Fin s => false) := by
    apply List.ofFn_injective
    rw [ofFn_inputState (by simp), List.ofFn_fin_append, List.ofFn_fin_append, List.ofFn_const]
    simp
  rw [h]
  funext i
  cases i using Fin.addCases with
  | left i =>
    cases i using Fin.addCases with
    | left j =>
      have e : order n m s ((j.castAdd m).castAdd s) = (j.castAdd s).castAdd m := by
        apply Fin.ext
        simp [order, slot, j.isLt]
      simp [frame, e]
    | right j =>
      have e : order n m s ((Fin.natAdd n j).castAdd s) = Fin.natAdd (n + s) j := by
        apply Fin.ext
        simp only [order, slot, Function.Embedding.coeFn_mk, Fin.val_castAdd, Fin.val_natAdd]
        split_ifs <;> omega
      simp [frame, e]
  | right j =>
    have e : order n m s (Fin.natAdd (n + m) j) = (Fin.natAdd n j).castAdd m := by
      apply Fin.ext
      simp only [order, slot, Function.Embedding.coeFn_mk, Fin.val_castAdd, Fin.val_natAdd]
      split_ifs <;> omega
    simp [frame, e]

private theorem place {gs : List GateCode} {f : (Fin n → Bool) → Fin m → Bool}
    (hc : IsClassical (n + m + s) gs)
    (heval : ∀ x y, (Circuit.ofCodes (n + m + s) gs).eval
        (ket (inputState (n + m + s) (List.ofFn x ++ List.ofFn y))) =
      ket (inputState (n + m + s) (List.ofFn x ++ List.ofFn (fun j => y j ^^ f x j)))) :
    Implements s (gs.map (GateCode.relabel (slot n m s))) f := by
  refine ⟨isClassical_map_relabel (order n m s) _ (fun _ => rfl) hc, fun x y => ?_⟩
  rw [classicalRun_map_relabel (order n m s) _ (fun _ => rfl) hc, pack]
  have he := heval x y
  rw [Circuit.eval_ofCodes_ket hc] at he
  have run : classicalRun gs (inputState (n + m + s) (List.ofFn x ++ List.ofFn y)) =
      inputState (n + m + s) (List.ofFn x ++ List.ofFn (fun j => y j ^^ f x j)) := by
    by_contra hne
    have h := congrArg (fun ψ : Qubits (n + m + s) =>
      ψ.ofLp (classicalRun gs (inputState (n + m + s) (List.ofFn x ++ List.ofFn y)))) he
    simp [ket_apply, hne] at h
  rw [run, ← pack]
  apply glue_comp_of_agreeOff
  have honto : Function.Bijective (order n m s) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨(order n m s).injective, by simp; omega⟩
  intro j hj
  obtain ⟨i, hi⟩ := honto.2 j
  exact (hj i hi).elim

variable {α : Type} {enc : α ↪ List Bool} {n m : α → ℕ}

/-- One polynomial-time generator for a clean oracle family. All widths are unary.
The `correct` field preserves arbitrary initial answers and restores all work qubits. -/
structure Family {α : Type} (enc : α ↪ List Bool) (n m : α → ℕ)
    (f : (a : α) → (Fin (n a) → Bool) → Fin (m a) → Bool) where
  work : α → ℕ
  gates : α → List GateCode
  input_poly : ComputableInPolyTime n enc encUnary
  output_poly : ComputableInPolyTime m enc encUnary
  work_poly : ComputableInPolyTime work enc encUnary
  gates_poly : ComputableInPolyTime gates enc (encList encGateCode)
  correct : ∀ a, Implements (work a) (gates a) (f a)

variable {f : (a : α) → (Fin (n a) → Bool) → Fin (m a) → Bool}

/-- Polynomial bounds on the entire register and on the number of gates, in terms
of the length of the public parameter. -/
theorem Family.bounds (D : Family enc n m f) :
    ∃ p q : Polynomial ℕ, ∀ a,
      n a + D.work a + m a ≤ p.eval (enc a).length ∧
      (D.gates a).length ≤ q.eval (enc a).length := by
  have hw : ComputableInPolyTime (fun a => n a + D.work a + m a) enc encUnary := by
    have := D.input_poly
    have := D.work_poly
    have := D.output_poly
    fun_prop
  have hg := (ComputableInPolyTime.length_list encGateCode).comp D.gates_poly
  obtain ⟨p, hp⟩ := hw.polyBounded.exists_polynomial
  obtain ⟨q, hq⟩ := hg.polyBounded.exists_polynomial
  exact ⟨p, q, fun a => ⟨hp a, hq a⟩⟩

/-- Compile a word function with the Bennett generator, truncating its result or
zero-padding to the declared answer length. -/
theorem exists_family_getD {F : α × List Bool → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hF : ComputableInPolyTime F (encProd enc encBits) encBits) :
    Nonempty (Family enc n m (fun a x j => (F (a, List.ofFn x)).getD j.val false)) := by
  obtain ⟨w, gates, _, hw, hg, hle, _, hc, he⟩ := exists_reversibleXorFamily_param hn hm hF
  let work a := w a - (n a + m a)
  have hp : ComputableInPolyTime work enc encUnary := by unfold work; fun_prop
  refine ⟨work, fun a => (gates a).map (GateCode.relabel (slot (n a) (m a) (work a))),
    hn, hm, hp, ?_, ?_⟩
  · unfold GateCode.relabel slot
    fun_prop
  intro a
  have width : n a + m a + work a = w a := Nat.add_sub_of_le (hle a)
  refine place (by rw [width]; exact hc a) ?_
  intro x y
  exact he a _ width.ge x y

end QromOT.CleanXor
