module

public import EchoOT.HonestSimulationDecisionLookup
public import EchoOT.NativeImplementationWireCopy
import all EchoOT.ProofInterface
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections

/-!
# The bounded read-only proof driver in the honest decision circuit

Each slot evaluates the proof provider's encoded next-action machine on the
current transcript. A read appends one answer through the live joint oracle
and a returned proof halts successfully. The transcript driver can be
instantiated with a bounded pad-and-append implementation on fixed wires.
-/

public section

namespace EchoOT.HonestSimulation.Decision

open ProofInterface
variable {A V X : Type}

/-- Run the driver's prefix for the allotted number of slots. A malformed
response mode fails closed. Read answers depend only on the current oracle. -/
@[expose] def driveReads (H : A → V) (next : List (Option V) → Instruction A V X) :
    ℕ → List (Option V) → Option X
  | 0, _ => none
  | fuel+1, log =>
    match next log with
    | .done out => some out
    | .read a => driveReads H next fuel (log ++ [some (H a)])
    | .program .. | .invalid => none

theorem driveReads_prefix (H : A → V)
    (p q : List (Option V) → Instruction A V X) (pre : List (Option V))
    (shift : ∀ log, p (pre ++ log) = q log)
    (fuel : ℕ) (log : List (Option V)) :
    driveReads H p fuel (pre ++ log) = driveReads H q fuel log := by
  induction fuel generalizing log with
  | zero => rfl
  | succ fuel ih =>
    simp only [driveReads, shift]
    cases q log <;> simp only [List.append_assoc, ih]

/-- A publicly bounded, read-only next-action program returns the same result
as the trusted action tree. The driver needs one extra slot to observe done. -/
theorem driveReads_exact [DecidableEq A] (H : A → V)
    (p : Action A V false X) (bound : ℕ) (fits : p.within bound) :
    driveReads H p.next (bound + 1) [] = some (p.run H).1 := by
  induction p generalizing bound with
  | done => rfl
  | read a choose ih =>
    cases bound with
    | zero => exact False.elim fits
    | succ bound =>
      change driveReads H (Action.read (write := false) a choose).next (bound+1)
        [some (H a)] = some ((choose (H a)).run H).1
      have shifted := driveReads_prefix H (Action.read (write := false) a choose).next
        (choose (H a)).next [some (H a)] (fun _ => rfl) (bound+1) []
      rw [List.append_nil] at shifted
      exact shifted.trans (ih (H a) bound (fits (H a)))
  | program p => cases p

/-- Tag an external joint-oracle response and drive the same encoded action
transcript with the resulting proof-domain value. -/
theorem driveReads_joint {K Q V Pad : ℕ → Type}
    [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (D : ProofDomains.Family K Q V Pad) (i : ℕ)
    [DecidableEq (Q i)] (H : D.oracle.Table i)
    (p : Action (Q i) (V i) false X) (bound : ℕ) (fits : p.within bound) :
    driveReads (fun a => D.proofAnswer i a (H (D.proofAddress i a))) p.next (bound + 1) [] =
      some ((D.readProgram i p).run H) := by
  simp_rw [← D.proof_table_apply i H]
  rw [driveReads_exact _ _ _ fits, D.readProgram_run]


section WireWords

open Cslib.Quantum Turing.MultiTapeTM

/-- Extend the canonical framed transcript with one encoded answer.
The wire value uses the proof domain's public codec. -/
@[expose] def appendAnswer (log answer : List Bool) : List Bool :=
  log ++ frame (true :: answer)

theorem appendAnswer_exact (code : V ↪ List Bool) (log : List (Option V)) (answer : V) :
    appendAnswer (encList (encOption code) log) (code answer) =
      encList (encOption code) (log ++ [some answer]) := by
  simp [appendAnswer, encList_append, encOption]

theorem appendAnswer_polytime :
    ComputableInPolyTime (fun p : List Bool × List Bool => appendAnswer p.1 p.2)
      (encPair encBits encBits) encBits := by
  let src := encPair encBits encBits
  have log := ComputableInPolyTime.fst encBits encBits
  have answer := ComputableInPolyTime.snd encBits encBits
  have marked : ComputableInPolyTime (fun p : List Bool × List Bool => true :: p.2) src encBits :=
    (ComputableTidilyInPolyTime.bitsCons (ComputableInPolyTime.const true).tidy answer.tidy).computableInPolyTime
  exact ComputableInPolyTime.bitsAppend log (ComputableInPolyTime.frame.comp marked)

/-- Keep the exact instruction serialization from the proof provider while
dropping the parameter frame used by the source machine interface. -/
@[expose] def actionWord {A V Input X : ℕ → Type} {write : Bool}
    (make : ∀ n, Input n → Action (A n) (V n) write (X n))
    (address : ∀ n, A n ↪ List Bool) (value : ∀ n, V n ↪ List Bool)
    (result : ∀ n, X n ↪ List Bool) (arg : Σ n, Input n × List (Option (V n))) : List Bool :=
  Instruction.encode (address arg.1) (value arg.1) (result arg.1)
    ((make arg.1 arg.2.1).next arg.2.2)

theorem actionWord_polytime {A V Input X : ℕ → Type} {write : Bool}
    {input : ∀ n, Input n ↪ List Bool} {address : ∀ n, A n ↪ List Bool}
    {value : ∀ n, V n ↪ List Bool} {result : ∀ n, X n ↪ List Bool}
    {make : ∀ n, Input n → Action (A n) (V n) write (X n)}
    (runtime : UniformAction input address value result make) :
    ComputableInPolyTime (actionWord make address value result)
      (encodeActionInput input value) encBits := by
  have encoded := runtime.computable.tidy.encoded.computableInPolyTime
  convert ComputableInPolyTime.dropFrame.comp encoded using 1
  funext arg
  rcases arg with ⟨n,x,log⟩
  exact (dropFrame_encPair_encBits encUnary n (actionWord make address value result ⟨n,x,log⟩)).symm


/-- Decode the canonical instruction prefix before routing the payload to a
public proof-address or proof-output codec. Write tags and truncated modes
return an empty payload. -/
@[expose] def readMode (word : List Bool) : Bool :=
  word.getD 0 false && word.getD 1 false && !(word.getD 2 true)

@[expose] def doneMode (word : List Bool) : Bool :=
  word.getD 0 false && !(word.getD 1 true)

@[expose] def modeWord (word : List Bool) : List Bool :=
  if readMode word then word.drop 3 else if doneMode word then word.drop 2 else []

theorem read_mode_exact (a : A ↪ List Bool) (v : V ↪ List Bool) (x : X ↪ List Bool) (i : A) :
    let w := Instruction.encode a v x (.read i)
    readMode w = true ∧ doneMode w = false ∧ modeWord w = a i := ⟨rfl,rfl,rfl⟩

theorem done_mode_exact (a : A ↪ List Bool) (v : V ↪ List Bool) (x : X ↪ List Bool) (out : X) :
    let w := Instruction.encode a v x (.done out)
    readMode w = false ∧ doneMode w = true ∧ modeWord w = x out := ⟨rfl,rfl,rfl⟩

theorem invalid_mode_exact (a : A ↪ List Bool) (v : V ↪ List Bool) (x : X ↪ List Bool) :
    let w := Instruction.encode a v x .invalid
    readMode w = false ∧ doneMode w = false ∧ modeWord w = [] := ⟨rfl,rfl,rfl⟩

theorem program_mode_exact (a : A ↪ List Bool) (v : V ↪ List Bool) (x : X ↪ List Bool)
    (i : A) (answer : V) :
    let w := Instruction.encode a v x (.program i answer)
    readMode w = false ∧ doneMode w = false ∧ modeWord w = [] := ⟨rfl,rfl,rfl⟩

theorem readMode_polytime : ComputableInPolyTime readMode encBits encBool := by
  unfold readMode
  fun_prop

theorem doneMode_polytime : ComputableInPolyTime doneMode encBits encBool := by
  unfold doneMode
  fun_prop

theorem modeWord_polytime : ComputableInPolyTime modeWord encBits encBits := by
  unfold modeWord
  have read := readMode_polytime
  have done := doneMode_polytime
  fun_prop



/-- Two control wires precede the decoded canonical payload. The input
width chooses a complete encoded instruction and the output width chooses
a native padded payload register. -/
@[expose] def instructionControls (word : List Bool) : List Bool :=
  readMode word :: doneMode word :: modeWord word

theorem instructionControls_polytime :
    ComputableInPolyTime instructionControls encBits encBits := by
  exact (ComputableTidilyInPolyTime.bitsCons readMode_polytime.tidy
    (ComputableTidilyInPolyTime.bitsCons doneMode_polytime.tidy modeWord_polytime.tidy)).computableInPolyTime

abbrev InstructionBlock (inputs outputs : OracleInputSize → ℕ) :=
  NativeImplementation.ClassicalBlock encOracleInputSize inputs outputs
    (fun p => instructionControls p.2)

/-- Compile a real native reversible block for instruction-mode dispatch.
Use its contiguous variant to drive a selected lookup with the read flag. -/
theorem instructionBlock_exists {inputs outputs : OracleInputSize → ℕ}
    (inputTime : ComputableInPolyTime inputs encOracleInputSize encUnary)
    (outputTime : ComputableInPolyTime outputs encOracleInputSize encUnary) :
    Nonempty (InstructionBlock inputs outputs) :=
  NativeImplementation.classicalBlock_exists inputTime outputTime
    (instructionControls_polytime.comp (ComputableInPolyTime.snd encOracleInputSize encBits))


end WireWords

end EchoOT.HonestSimulation.Decision
