module

public import EchoOT.LocalUC
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Native controller port implementation

A controller wrapping another controller can recover the latter's exact input
view by truncating its own input again. A private readout consumes an
activation while the same controller retains control and the endpoint and
oracle remain fixed.
-/

public section

namespace EchoOT.NativeImplementation

open LocalUC Cslib Cslib.Quantum Turing.MultiTapeTM

/-- This convention is the physical controller's one-bit truncation flag
followed by the prefix of its incoming word. -/
@[expose] def capped (budget : ℕ) (word : Word) : Word :=
  (!(word.drop budget).isEmpty) :: word.take budget

/-- Recover a stricter input view from an already capped word. -/
@[expose] def recap (budget : ℕ) : Word → Word
  | [] => [false]
  | overflow :: seen => (overflow || !(seen.drop budget).isEmpty) :: seen.take budget

theorem recap_capped (word : Word) {small large : ℕ} (h : small ≤ large) :
    recap small (capped large word) = capped small word := by
  simp only [recap, capped, List.take_take, Nat.min_eq_left h]
  congr 1
  have cases : small < word.length ↔ large < word.length ∨ small < min large word.length := by
    omega
  apply Bool.eq_iff_iff.mpr
  simpa only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    ← List.length_pos_iff, List.length_drop, List.length_take, Nat.sub_pos_iff_lt] using cases.symm

theorem recap_controller {O : Oracle} (A S : Controller O) (n : ℕ) (word : Word)
    (cap : A.receive.eval n ≤ S.receive.eval n) :
    recap (A.receive.eval n) (S.read n word) = A.read n word := by
  change recap (A.receive.eval n) (capped (S.receive.eval n) word) = capped (A.receive.eval n) word
  exact recap_capped word cap

theorem recap_polytime {X : Type} {code : X ↪ List Bool} {cap : X → ℕ} {word : X → Word}
    (capTime : ComputableInPolyTime cap code encUnary)
    (wordTime : ComputableInPolyTime word code encBits) :
    ComputableInPolyTime (fun x => recap (cap x) (word x)) code encBits := by
  let T := ComputableTidilyInPolyTime.bitsTail.comp wordTime.tidy
  have H := (ComputableTidilyInPolyTime.headD (encA := encBool) (encL := encBits) false).comp wordTime.tidy
  have TD := ComputableTidilyInPolyTime.bitsDropWithInput T capTime.tidy
  have omitted := ComputableTidilyInPolyTime.bitsIsEmpty.comp TD
  have combine : ComputableTidilyInPolyTime (fun p : Bool × Bool => p.1 || !p.2)
      (encPair encBool encBool) encBool := ComputableTidilyInPolyTime.of_finite _
  have body := ComputableTidilyInPolyTime.bitsCons (combine.comp (H.prod omitted))
    (ComputableTidilyInPolyTime.bitsTakeWithInput T capTime.tidy)
  refine body.computableInPolyTime.of_enc_eq fun x => ?_
  cases h : word x <;> simp [recap, h]

/-- One clock bound for initialization, all simulated activations, and a final
halt. The bound depends on the wrapped adversary and simulator work only. -/
theorem exists_wrapper_budget (setup perCall : ℕ → ℕ) (calls : Budget)
    (setupPoly : PolynomiallyBounded setup) (perCallPoly : PolynomiallyBounded perCall) :
    ∃ total : Budget, ∀ n, setup n + calls.eval n * perCall n + 1 ≤ total.eval n := by
  have poly : PolynomiallyBounded (fun n => setup n + calls.eval n * perCall n + 1) :=
    (setupPoly.add (calls.polynomiallyBounded.mul perCallPoly)).add (PolynomiallyBounded.const 1)
  obtain ⟨scale, degree, bound⟩ := polynomiallyBounded_iff_le.mp poly
  exact ⟨⟨scale, degree⟩, bound⟩

/-- Set a simulator's input budget from its own reply sizes and the wrapped
adversary's input cap. The cap works for every environment mail word,
including one of arbitrary length. -/
theorem exists_wrapper_receive {O : Oracle} (A : Controller O) (replies : ℕ → ℕ)
    (repliesPoly : PolynomiallyBounded replies) :
    ∃ receive : Budget, ∀ n,
      A.receive.eval n ≤ receive.eval n ∧ replies n ≤ receive.eval n := by
  obtain ⟨scale, degree, bound⟩ := polynomiallyBounded_iff_le.mp
    (A.receive.polynomiallyBounded.add repliesPoly)
  refine ⟨⟨scale, degree⟩, fun n => ⟨?_, ?_⟩⟩
  · exact (Nat.le_add_right _ _).trans (bound n)
  · exact (Nat.le_add_left _ _).trans (bound n)

/-- The empty reply and a successful no-op write can select two different
native circuit descriptions if neither frame is truncated. -/
theorem private_reply_lengths {O : Oracle} (S : Controller O) (n : ℕ) (pub : Word)
    (cap : (frame pub (.reply [true])).length ≤ S.receive.eval n) :
    (S.read n (frame pub (.reply [true]))).length =
      (S.read n (frame pub (.reply []))).length + 1 := by
  have lengthFrame (w : Word) : (frame pub (.reply w)).length = 2 * pub.length + 3 + w.length := by
    simp only [LocalUC.frame, length_encPair, encBits_apply, Mail.word, List.length_cons]
    omega
  have short : (frame pub (.reply [])).length ≤ S.receive.eval n := by
    rw [lengthFrame] at cap ⊢
    simp only [List.length_cons, List.length_nil] at cap ⊢
    omega
  simp only [Controller.read, List.length_cons, List.length_take]
  rw [Nat.min_eq_right cap, Nat.min_eq_right short, lengthFrame, lengthFrame]
  simp only [List.length_cons, List.length_nil]

/-- List the wrapped controller's possible native programs after input
truncation. The index used for dispatch is the length of its reconstructed
input word. There are polynomially many candidates even for unbounded mail. -/
@[expose] def candidates {O : Oracle} (A : Controller O) (n : ℕ) : List OracleCircuitDescription :=
  (List.range (A.receive.eval n + 2)).map (A.circuit.description n)

theorem candidates_contains {O : Oracle} (A : Controller O) (n : ℕ) (word : Word) :
    (A.circuit.description n (A.read n word).length) ∈ candidates A n := by
  apply List.mem_map.mpr
  refine ⟨(A.read n word).length, List.mem_range.mpr ?_, rfl⟩
  have bounded := A.read_length_le n word
  omega

theorem candidates_polytime {O : Oracle} (A : Controller O) :
    ComputableInPolyTime (candidates A) encUnary (encList encOracleCircuitDescription) := by
  have len : ComputableInPolyTime (fun n => A.receive.eval n + 2) encUnary encUnary := by
    unfold Budget.eval
    fun_prop
  have args : ComputableInPolyTime (fun p : ℕ × ℕ => (⟨p.1, p.2⟩ : OracleInputSize))
      (encPair encUnary encUnary) encOracleInputSize :=
    encOracleInputSize_mk_polyTime (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have gen := A.circuit.computableInPolyTime_description.comp args
  have range := ComputableTidilyInPolyTime.range.computableInPolyTime.comp len
  exact (ComputableTidilyInPolyTime.mapWithInput range.tidy gen.tidy).computableInPolyTime

/-- Charging all candidates at each simulated activation gives a polynomial
budget. The environment's program and activation clock play no role. -/
theorem candidates_resources {O : Oracle} (A : Controller O) :
    ∃ cost : ℕ → ℕ, PolynomiallyBounded cost ∧
      ∀ n, ((candidates A n).map fun D => D.width + D.instructions.length).sum ≤ cost n := by
  have lenPoly : PolynomiallyBounded (fun n => A.receive.eval n + 2) :=
    A.receive.polynomiallyBounded.add (PolynomiallyBounded.const 2)
  obtain ⟨B, _, BPoly, bound⟩ := A.circuit.exists_computable_resource_bound lenPoly
  refine ⟨fun n => (A.receive.eval n + 2) * B n, lenPoly.mul BPoly, fun n => ?_⟩
  refine (List.sum_le_length_nsmul _ (B n) ?_).trans ?_
  · intro k hk
    obtain ⟨D, mem, rfl⟩ := List.mem_map.mp hk
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp mem
    exact bound n l (List.mem_range.mp hl).le
  · simp [candidates]

end EchoOT.NativeImplementation
