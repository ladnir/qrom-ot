module

public import EchoOT.HonestSimulationDecisionWitness
public import EchoOT.NativeImplementationPadding
public import EchoOT.NativeImplementationRoute

/-!
# Physical support of a retained history bank

A circuit using only the active prefix preserves any classical readout
of the higher wires. The statement uses the full state and allows the
history bank to be entangled with the live prefix.
-/

public section

namespace EchoOT.HonestSimulation.Decision.Deferred

open Cslib.Quantum NativeImplementation Finset
open scoped BigOperators

private theorem embed_ket {small large : ℕ} (e : Fin small ↪ Fin large) (x : Fin large → Bool) :
    embedState e x (ket (x ∘ e)) = ket x := by
  classical
  ext y
  unfold ket
  rw [embedState_apply]
  change (if AgreeOff e y x then (ket (x ∘ e)).ofLp (y ∘ e) else 0) =
    (ket x).ofLp y
  by_cases same : y = x
  · subst y
    simp [ket_apply, AgreeOff]
  · by_cases aligned : AgreeOff e y x
    · have diff : y ∘ e ≠ x ∘ e := by
        intro eq
        apply same
        funext j
        by_cases haveWire : ∃ i, e i = j
        · obtain ⟨i,rfl⟩ := haveWire
          exact congrFun eq i
        · exact aligned j (fun i eq => haveWire ⟨i,eq⟩)
      simp [ket_apply, same, aligned, diff]
    · simp [ket_apply, same, aligned]

/-- Native code on a verified prefix preserves every outcome label read
solely from the protected suffix. The support condition is pointwise, so it
also covers coherent combinations of histories and garbage states. -/
theorem protects_suffix {small large a b : ℕ} (fits : small ≤ large)
    (H : (Fin a → Bool) → Fin b → Bool) (codes : OracleCircuit)
    (valid : ∀ g ∈ codes, g.WellFormed a b small)
    {S : Type} (read : (Fin large → Bool) → S)
    (onlyHigh : ∀ x y, (∀ j : Fin large, small ≤ j.val → x j = y j) → read x = read y)
    (s : S) (v : Qubits large)
    (supported : ∀ x, read x ≠ s → v.ofLp x = 0) :
    ∀ y, read y ≠ s → ((OracleCircuit.toCircuit large H codes).eval v).ofLp y = 0 := by
  classical
  intro y deleted
  let E := blockEmb 0 (show 0 + small ≤ large by omega)
  let C := Circuit.eval (OracleCircuit.toCircuit large H codes)
  change (C v).ofLp y = 0
  conv_lhs => rw [← sum_smul_ket v, map_sum]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  apply sum_eq_zero
  intro x _
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply]
  by_cases used : read x = s
  · have disagree : ¬ AgreeOff E y x := by
      intro together
      apply deleted
      refine (onlyHigh y x ?_).trans used
      intro j hi
      apply together j
      intro k eq
      have wire := congrArg Fin.val eq
      simp only [E, blockEmb_apply_val] at wire
      exact (not_lt_of_ge hi) (wire ▸ k.isLt)
    rw [← embed_ket E x]
    change v.ofLp x •
      ((OracleCircuit.toCircuit large H codes).eval (embedState E x (ket (x ∘ E)))).ofLp y = 0
    rw [nativeProgram_extend fits H codes valid, embedState_apply, ite_eq_right disagree, smul_zero]
  · rw [supported x used, zero_smul]


/-- A reversible classical router may use earlier records as controls.
Saving a protected record requires that every gate target lie elsewhere. -/
theorem protects_classical {w : ℕ} {codes : List GateCode}
    (valid : GateCode.IsClassical w codes) (keepWire : Fin w → Prop)
    {S : Type} (read : (Fin w → Bool) → S)
    (related : ∀ x y, (∀ j, keepWire j → x j = y j) → read x = read y)
    (untouched : ∀ g ∈ codes, ∀ j, keepWire j → g.2.1 ≠ j.val)
    (s : S) (v : Qubits w)
    (supported : ∀ x, read x ≠ s → v.ofLp x = 0) :
    ∀ y, read y ≠ s → ((Circuit.ofCodes w codes).eval v).ofLp y = 0 := by
  classical
  let run := GateCode.classicalRun (m := w) codes
  have inj : Function.Injective run := by
    intro a b same
    have own := classicalAmplitude valid (ket a) a
    have other := classicalAmplitude valid (ket a) b
    have amps := own.symm.trans (by simpa only [run, same] using other)
    simpa [ket_apply, eq_comm] using amps
  have on := Finite.surjective_of_injective inj
  intro y wrong
  obtain ⟨x, rfl⟩ := on y
  have stable : read (run x) = read x := by
    apply related
    intro j hj
    rw [← readBit_fin (run x) j, ← readBit_fin x j]
    exact GateCode.readBit_classicalRun_of_forall_ne (fun g hg => untouched g hg j hj) x
  rw [classicalAmplitude valid v x]
  exact supported x (fun agrees => wrong (stable.trans agrees))


end EchoOT.HonestSimulation.Decision.Deferred
