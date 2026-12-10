module

public import EchoOT.NativeProofAdmission
public import EchoOT.SenderLWE
public import EchoOT.ProofDomains
import all EchoOT.SenderLWE
import all EchoOT.LocalUC

/-!
# Computational admission for completeness and soundness tests

A certificate has one ordinary native circuit, with a fixed input and
normalized advice supplied before the fresh table. It matches the
distribution of the encoded submissions at each live oracle and checks
actual syntactic width, gate, and query counts. No proof error appears in
the certificate.
-/

public section

namespace EchoOT.NativeProofAdmission

open LocalUC
open Cslib.Quantum Turing.MultiTapeTM
open scoped BigOperators

variable {O : Oracle} {n : ℕ}
variable (P : SenderLWE.NativeTest O n)

noncomputable def readout (w : Word) (H : O.Table n) : PMF Word :=
  let D := P.circuit.description n w.length
  let reorder := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.arrowCongr (finCongr (P.inputWidth w.length)).symm (Equiv.refl Bool))
  let aux : Qubits D.quantumInputWidth := reorder P.advice
  let target (a : Fin D.queryWidth → Bool) : Fin D.responseWidth → Bool :=
    let a' := a ∘ (finCongr (P.queryWidth w.length)).symm
    O.encode n a' (H a') ∘ finCongr (P.responseWidth w.length)
  P.circuit.output n w target aux (by simp [aux, P.normalized])

/-- Decode the fixed native output register at the proof port. A malformed
length frame abstains, using the empty encoding of `Option.none`. -/
def submissionWord (raw : Word) : Word :=
  (unpadWord raw).getD []

@[simp] theorem submissionWord_padded (w : Word) (pad : ℕ) :
    submissionWord (paddedWord w pad) = w := by
  simp only [submissionWord, unpad_padded, Option.getD_some]

/-- A single output width supports every submission at the declared
payload cap, including abstention and nonempty request words. -/
theorem submissionWord_at_width (cap : ℕ) (w : Word) (fits : w.length ≤ cap) :
    ∃ raw : Word, raw.length = 2 * cap + 1 ∧ submissionWord raw = w := by
  refine ⟨paddedWord w (2 * (cap - w.length)), ?_, submissionWord_padded _ _⟩
  simp only [paddedWord, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- This circuit's output is the submission at the actual proof port.
The reference weights are those of the trusted prefix instrument, for
each original QROM table and each possible terminal word. -/
structure SubmissionCircuit (O : Oracle) (n : ℕ) (inputCap : ℕ)
    (budget : OracleCircuit.Resources) (submissions : O.Table n → Word → ℝ) where
  native : SenderLWE.NativeTest O n
  input : Word
  inputFits : input.length ≤ inputCap
  cost : ∀ l ≤ inputCap, let D := native.circuit.description n l
    D.instructions.Within D.width budget
  implements : ∀ H w, (((readout native input H).map submissionWord) w).toReal = submissions H w

section Packed

open ProofInterface
variable {K A V Pad I W P : Type}
variable [Fintype K] [Nonempty K] [DecidableEq K] [Fintype A] [DecidableEq A]
variable [Fintype V] [Nonempty V]
variable {Key Q Val Pads : ℕ → Type}
variable [∀ j, Fintype (Key j)] [∀ j, Nonempty (Key j)]
variable [∀ j, Fintype (Val j)] [∀ j, Nonempty (Val j)]
variable (D : ProofDomains.Family Key Q Val Pads) (i : ℕ)
variable (inputCap : ℕ) (budget : OracleCircuit.Resources)
variable [DecidableEq (Key i)] [Fintype (Q i)] [DecidableEq (Q i)]
variable (statement : I ↪ Word) (witness : W ↪ Word) (proof : P ↪ Word)

noncomputable def submitted {Z M X : Type} [Fintype Z] [Fintype M]
    (pre : Prefix (Key i) (Q i) (Val i) Z M (D i).answerWidth)
    (select : M → Option X) (wire : X ↪ Word) (H : D.oracle.Table i) (w : Word) : ℝ :=
  ∑ m, if encOption wire (select m) = w then ‖pre.branch (D.tables i H) m‖ ^ 2 else 0

/-- Native computational admission for a completeness experiment. The
witness stays part of the trusted request codec. -/
def CompletenessMember {Z M : Type} [Fintype Z] [Fintype M] {good : I → W → Prop}
    (test : CompletenessTest (Key i) (Q i) (Val i) I W Z M (D i).answerWidth good) : Prop :=
  Nonempty (SubmissionCircuit D.oracle i inputCap budget
    (submitted D i test.pre (fun m => (test.select m).map Subtype.val) (encPair statement witness)))

/-- Native computational admission for a soundness experiment. The
observer writes its actual statement and purported proof on the port. -/
def SoundnessMember {Z M : Type} [Fintype Z] [Fintype M]
    (test : SoundnessTest (Key i) (Q i) (Val i) I P Z M (D i).answerWidth) : Prop :=
  Nonempty (SubmissionCircuit D.oracle i inputCap budget
    (submitted D i test.pre test.submit (encPair statement proof)))

end Packed

section Adaptive

open ProofInterface
noncomputable def acceptNative {O : Oracle} (C : Controller O) (i : ℕ)
    (word : Word) (H : O.Table i) (u : EuclideanSpace ℂ (Unit × C.Memory i)) : ℝ :=
  ∑ o : C.Outcome i word,
    if (List.ofFn o).headD false then ‖C.branch i word H o u‖ ^ 2 else 0

variable {Keys Q Values Pads : ℕ → Type}
variable [∀ j, Fintype (Keys j)] [∀ j, Nonempty (Keys j)]
variable [∀ j, Fintype (Values j)] [∀ j, Nonempty (Values j)]
variable (D : ProofDomains.Family Keys Q Values Pads) (i : ℕ)
variable [DecidableEq (Keys i)] [Fintype (Q i)] [DecidableEq (Q i)]
variable {I W P Z M : Type} [Fintype Z] [Fintype M] {valid : I → W → Prop}
variable (statement : I ↪ Word) (witness : W ↪ Word) (proof : P ↪ Word)

abbrev Adapted := AdaptiveProof.Test (Keys i) (Q i) (Values i) I W P Z M (D i).answerWidth valid

/-- The two circuits use the same physical memory. The first stage emits
the caller's actual request and its retained history. The continuation is
invoked on the current oracle and the first stage's unnormalized residual.
The shared isometry describes the same physical wire state in both
stages. It is never run as an uncharged operation. -/
structure AdaptiveCircuit (inputCap : ℕ) (budget : OracleCircuit.Resources)
    (test : Adapted (Z := Z) (M := M) (I := I) (W := W) (P := P) (valid := valid) D i) where
  controller : Controller D.oracle
  entry : Word
  entryFits : entry.length ≤ inputCap
  resumeFits : controller.receive.eval i + 1 ≤ inputCap
  code : M ↪ Word
  initial : EuclideanSpace ℂ (Unit × controller.Memory i)
  normalized : ‖initial‖ = 1
  sameMemory : ProofInterface.Workspace (Keys i) (Q i) Z (D i).answerWidth →ₗᵢ[ℂ]
    EuclideanSpace ℂ (Unit × controller.Memory i)
  costs : ∀ l ≤ inputCap, let desc := controller.circuit.description i l
    desc.instructions.Within desc.width budget
  outcome : D.oracle.Table i → M ↪ controller.Outcome i entry
  packet : ∀ H m,
    unpadWord (List.ofFn (outcome H m)) =
      some (encPair code (encOption (encPair statement witness))
        (m, (((test.prepare m).run (D.tables i H).1).1).map Subtype.val))
  amplitude : ∀ H m, controller.branch i entry H (outcome H m) initial =
    sameMemory (test.before.branch (D.tables i H) m)
  noOther : ∀ H o, (∀ m, outcome H m ≠ o) → controller.branch i entry H o initial = 0
  continuation : ∀ (H : D.oracle.Table i) m p u,
    acceptNative controller i
        (controller.read i (encPair code (encOption (encPair statement proof)) (m,p))) H
        (sameMemory u) =
      (test.after m p).score
        (Tables.encode (D.tables i H) test.before.mr test.before.proof) u

/-- A computational adaptive class, defined wholly in terms of the actual
bounded observer circuits and canonical port words. -/
def adaptiveComputational (inputCap : ℕ) (budget : OracleCircuit.Resources) (valid : I → W → Prop) :
    AdaptiveProof.Admissible (Keys i) (Q i) (Values i) I W P (D i).answerWidth valid where
  allows := fun test => Nonempty (AdaptiveCircuit D i statement witness proof inputCap budget test)

/-- Fix the public codecs and native resource caps before specifying any
of the proof schemes or their error bounds. All three components ask for
ordinary bounded observer implementations. -/
def computational (inputCap : ℕ) (budget : OracleCircuit.Resources) (valid : I → W → Prop) :
    ProofInterface.Admissible (Keys i) (Q i) (Values i) I W P (D i).answerWidth valid where
  completeness := fun test => CompletenessMember D i inputCap budget statement witness test
  soundness := fun test => SoundnessMember D i inputCap budget statement proof test
  zeroKnowledge := fun test =>
    (adaptiveComputational D i statement witness proof inputCap budget valid).allows
      (AdaptiveProof.fromFlat test)
end Adaptive


end EchoOT.NativeProofAdmission
