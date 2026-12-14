module

public import EchoOT.Execution
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Probability.PMF

/-!
# The single-session local-QROM UC experiment

The environment and the adversary (or simulator) alternate control by sending
classical words. While in control, each may call its own ports and continue
with the replies. Their circuits act only on their private registers. They
share one oracle table with the endpoint. The ideal simulator also has an
entry-write port. The environment's decision ends the experiment.

This file defines the realization target. Trusted sampling, codecs and
lowering of the honest protocol's classical oracle operations to this port
remain separate implementation obligations.
-/

public section

namespace EchoOT.LocalUC

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Turing.MultiTapeTM
open scoped NNReal ENNReal

abbrev Word := List Bool
abbrev Bits (n : Nat) := Fin n → Bool

/-- Fixed wire widths for each parameter. The range can depend on the
address, so distinct domains can use different finite answer types. -/
structure Oracle where
  addressWidth : Nat → Nat
  answerWidth : Nat → Nat
  Value : (n : Nat) → Bits (addressWidth n) → Type
  finite : ∀ n a, Fintype (Value n a)
  nonempty : ∀ n a, Nonempty (Value n a)
  encode : ∀ n a, Value n a ↪ Bits (answerWidth n)

abbrev Oracle.Address (O : Oracle) (n : Nat) := Bits (O.addressWidth n)
abbrev Oracle.Table (O : Oracle) (n : Nat) := (a : O.Address n) → O.Value n a
abbrev Oracle.Entry (O : Oracle) (n : Nat) := (a : O.Address n) × O.Value n a

noncomputable def Oracle.sample (O : Oracle) (n : Nat) : PMF (O.Table n) :=
  letI := O.finite n
  letI := O.nonempty n
  Probability.PMF.uniformOfFintype (O.Table n)

def Oracle.write (O : Oracle) (n : Nat) (table : O.Table n)
    (a : O.Address n) (b : O.Value n a) : O.Table n :=
  Function.update table a b

@[simp] theorem Oracle.write_same (O : Oracle) (n : Nat) (table : O.Table n)
    (a : O.Address n) (b : O.Value n a) : O.write n table a b a = b :=
  by simp [Oracle.write]

@[simp] theorem Oracle.write_other (O : Oracle) (n : Nat) (table : O.Table n)
    (a : O.Address n) (b : O.Value n a) {q : O.Address n} (h : q ≠ a) :
    O.write n table a b q = table q := by simp [Oracle.write, h]

structure Budget where
  scale : Nat
  degree : Nat

@[expose] def Budget.eval (B : Budget) (n : Nat) : Nat := B.scale * (n + 1) ^ B.degree

theorem Budget.polynomiallyBounded (B : Budget) : PolynomiallyBounded B.eval :=
  polynomiallyBounded_iff_le.mpr ⟨B.scale, B.degree, fun _ => le_rfl⟩

/-- A polynomial-time native generator supplies each circuit. Unmeasured
wires are the consecutive suffix after the output prefix, in wire order. -/
structure Controller (O : Oracle) where
  circuit : UniformOracleCircuitFamily
  workspace : Nat → Nat
  receive : Budget
  activations : Budget
  input_width : ∀ n l, (circuit.description n l).quantumInputWidth = workspace n
  output_width : ∀ n l,
    (circuit.description n l).outputWidth + workspace n = (circuit.description n l).width
  query_width : ∀ n l, (circuit.description n l).queryWidth = O.addressWidth n
  answer_width : ∀ n l, (circuit.description n l).responseWidth = O.answerWidth n

namespace Controller

variable {O : Oracle} (C : Controller O) (n : Nat) (x : Word)

def suffixWires :
    {j // ¬ ∃ i, CircuitPort.replyWires C.circuit n x i = j} ≃ Fin (C.workspace n) := by
  let D := CircuitPort.Description C.circuit n x
  have layout : D.outputWidth + C.workspace n = D.width := C.output_width n x.length
  have before (j : Fin D.width) :
      (∃ i, CircuitPort.replyWires C.circuit n x i = j) ↔ j.val < D.outputWidth := by
    constructor
    · rintro ⟨i, rfl⟩
      exact i.isLt
    · intro h
      exact ⟨⟨j.val, h⟩, Fin.ext rfl⟩
  refine ⟨fun j => ⟨j.val.val - D.outputWidth, ?_⟩,
    fun i => ⟨⟨D.outputWidth + i.val, ?_⟩, ?_⟩, ?_, ?_⟩
  · have h := (not_congr (before j.val)).mp j.property
    have hj := j.val.isLt
    omega
  · have hi := i.isLt
    change D.outputWidth + i.val < D.width
    omega
  · rw [before]
    simp
  · intro j
    apply Subtype.ext
    apply Fin.ext
    have h := (not_congr (before j.val)).mp j.property
    change D.outputWidth + (j.val.val - D.outputWidth) = j.val.val
    omega
  · intro i
    apply Fin.ext
    change D.outputWidth + i.val - D.outputWidth = i.val
    omega

def table (H : O.Table n) : CircuitPort.Table C.circuit n x := fun a =>
  let a' := a ∘ (finCongr (C.query_width n x.length)).symm
  O.encode n a' (H a') ∘ finCongr (C.answer_width n x.length)

abbrev Outcome := CircuitPort.Reply C.circuit n x
abbrev Memory := Bits (C.workspace n)

noncomputable def inputOrder (R : Type) [Fintype R] :
    EuclideanSpace ℂ (R × C.Memory n) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (R × CircuitPort.InputLabel C.circuit n x) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ <|
    (Equiv.refl R).prodCongr <| Equiv.arrowCongr
      (finCongr (C.input_width n x.length)).symm (Equiv.refl Bool)

private noncomputable def outputOrder (R : Type) [Fintype R] :
    EuclideanSpace ℂ (R × CircuitPort.Workspace C.circuit n x) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (R × C.Memory n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ <|
    (Equiv.refl R).prodCongr <| Equiv.arrowCongr (suffixWires C n x) (Equiv.refl Bool)

/-- The active circuit receives its own register and incoming classical word.
The inactive controller and external reference index the joint input rows. -/
noncomputable def branch {R : Type} [Fintype R] (H : O.Table n) (o : C.Outcome n x)
    (v : EuclideanSpace ℂ (R × C.Memory n)) : EuclideanSpace ℂ (R × C.Memory n) :=
  outputOrder C n x R (CircuitPort.jointBranch C.circuit n x (C.table n x H) o
    (inputOrder C n x R v))

theorem branch_total {R : Type} [Fintype R] (H : O.Table n)
    (v : EuclideanSpace ℂ (R × C.Memory n)) :
    ∑ o, ‖C.branch n x H o v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [branch, LinearIsometryEquiv.norm_map]
  rw [CircuitPort.joint_total, LinearIsometryEquiv.norm_map]

/-- The incoming word port supplies a prefix and a flag recording whether a
suffix was omitted. A controller uses the same convention in both worlds. -/
@[expose] def read (w : Word) : Word :=
  (!(w.drop (C.receive.eval n)).isEmpty) :: w.take (C.receive.eval n)

theorem read_length_le (w : Word) : (C.read n w).length ≤ C.receive.eval n + 1 := by
  simp [read]

/-- The native generator bounds active wires and all interpreted gates,
including calls to the session oracle, on every actual activation input. -/
theorem exists_step_bound : ∃ B : Nat → Nat, PolynomiallyBounded B ∧ ∀ n w,
    let D := C.circuit.description n (C.read n w).length
    D.width + D.instructions.length ≤ B n := by
  have poly : PolynomiallyBounded (fun n => C.receive.eval n + 1) := by
    refine polynomiallyBounded_iff_le.mpr ⟨C.receive.scale + 1, C.receive.degree, fun n => ?_⟩
    unfold Budget.eval
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
  obtain ⟨B, _, p, h⟩ := C.circuit.exists_computable_resource_bound poly
  exact ⟨B, p, fun n w => h n _ (C.read_length_le n w)⟩

/-- Every complete sequence within the controller's activation clock has
polynomial total native wire and instruction cost, including preprocessing.
Each coherent oracle call contributes an instruction. -/
theorem exists_history_bound : ∃ B : Nat → Nat, PolynomiallyBounded B ∧ ∀ n (words : List Word),
    words.length ≤ C.activations.eval n →
    (words.map (fun w => let D := C.circuit.description n (C.read n w).length
      D.width + D.instructions.length)).sum ≤ B n := by
  obtain ⟨B, poly, step⟩ := C.exists_step_bound
  refine ⟨fun n => C.activations.eval n * B n, C.activations.polynomiallyBounded.mul poly, ?_⟩
  intro n words clock
  refine (List.sum_le_length_nsmul _ (B n) ?_).trans ?_
  · intro k hk
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hk
    exact step n w
  · rw [List.length_map, nsmul_eq_mul, Nat.cast_id]
    exact Nat.mul_le_mul_right (B n) clock

end Controller

/-- Port decoders reject malformed words. The cancellation laws keep accepted
words canonical. The trusted codec algorithms need a separate cost proof. -/
structure Codec (α : Type) where
  encode : α → Word
  decode : Word → Option α
  decode_encode : ∀ a, decode (encode a) = some a
  canonical : ∀ {w a}, decode w = some a → encode a = w

inductive Owner where
  | environment
  | side
  deriving DecidableEq

inductive Mail where
  | start
  | reply (payload : Word)
  | message (payload : Word)
  | inactive

@[expose] def Mail.word : Mail → Word
  | .start => [false, false]
  | .reply w => false :: true :: w
  | .message w => true :: false :: w
  | .inactive => [true, true]

/-- Form the public header and the currently active actor's own mail word. -/
@[expose] def frame (publicSetup : Word) (mail : Mail) : Word :=
  encPair encBits encBits (publicSetup, mail.word)

/-- A unary payload length and zero padding allow one circuit output width
to carry differently sized commands on different measured branches. -/
def paddedWord (w : Word) (padding : Nat) : Word :=
  List.replicate w.length true ++ false :: (w ++ List.replicate padding false)

private def scanLength (len : Nat) : Word → Option (Nat × Word)
  | [] => none
  | false :: w => some (len, w)
  | true :: w => scanLength (len + 1) w

private theorem scanLength_pad (len extra : Nat) (w : Word) :
    scanLength len (List.replicate extra true ++ false :: w) = some (len + extra,w) := by
  induction extra generalizing len with
  | zero => simp [scanLength]
  | succ k ih => simp [List.replicate_succ, scanLength, ih]; omega

def unpadWord (w : Word) : Option Word := do
  let (len, data) ← scanLength 0 w
  if len ≤ data.length ∧ (data.drop len).all (!·) then some (data.take len) else none

@[simp] theorem unpad_padded (w : Word) (padding : Nat) :
    unpadWord (paddedWord w padding) = some w := by
  simp [paddedWord, unpadWord, scanLength_pad]

/-- Separate syntax prevents the environment from reaching the scheduler,
corrupt endpoints, or the programming port. -/
inductive EnvAction where
  | party (i : Fin 2) (w : Word)
  | send (w : Word)
  | output (b : Bool)
  | invalid

private def EnvAction.ofPayload : Word → EnvAction
  | false :: false :: w => .party 0 w
  | false :: true :: w => .party 1 w
  | true :: false :: w => .send w
  | [true, true, b] => .output b
  | _ => .invalid

def EnvAction.decode (word : Word) : EnvAction :=
  (unpadWord word).elim .invalid EnvAction.ofPayload

inductive SideAction where
  | party (i : Fin 2) (w : Word)
  | send (w : Word)
  | schedule (w : Word)
  | program (w : Word)
  | halt
  | invalid

private def SideAction.ofPayload : Word → SideAction
  | false :: false :: w => .party 0 w
  | false :: true :: w => .party 1 w
  | true :: false :: w => .send w
  | true :: true :: false :: w => .schedule w
  | true :: true :: true :: w => .program w
  | [true] => .halt
  | _ => .invalid

def SideAction.decode (word : Word) : SideAction :=
  (unpadWord word).elim .invalid SideAction.ofPayload

/-- A private readout may retain arbitrary trailing bits. This prefix makes
the measured word an invalid command, so those bits never reach a port. -/
@[simp] theorem SideAction.decode_private (w : Word) :
    SideAction.decode (false :: true :: w) = .invalid := by
  simp [SideAction.decode, unpadWord, scanLength]

/-- `route` is instantiated by `Execution.real` and `Execution.ideal` below.
It receives neither actor's private workspace, mailbox, nor output bit. -/
structure Endpoint (O : Oracle) (n : Nat) (T : Type) where
  In : Type
  Out : Type
  NetQ : Type
  NetR : Type
  partyInput : Codec In
  partyOutput : Codec Out
  networkQuery : Codec NetQ
  networkReply : Codec NetR
  route : T → Execution.Command In NetQ → Execution.Reply Out NetR × T
  writes : Option (Codec (O.Entry n))

structure Cursor (O : Oracle) (n : Nat) (T : Type) where
  endpoint : T
  table : O.Table n
  next : Owner := .environment
  mail : Mail := .start
  envLeft : Nat
  sideLeft : Nat

inductive Progress (O : Oracle) (n : Nat) (T : Type) where
  | done (bit : Bool)
  | resume (s : Cursor O n T)

section Scheduling

variable {O : Oracle} {n : Nat} {T : Type} (M : Endpoint O n T)

private def acknowledge (s : Cursor O n T) (reply : Word) : Cursor O n T :=
  {s with mail := .reply reply}

private def encodeReply (r : Execution.Reply M.Out M.NetR) : Word :=
  match r with
  | .party none => []
  | .party (some p) => true :: M.partyOutput.encode p
  | .network r => true :: M.networkReply.encode r

private def call (s : Cursor O n T) (q : Execution.Command M.In M.NetQ) : Cursor O n T :=
  let (answer, next) := M.route s.endpoint q
  acknowledge {s with endpoint := next} (encodeReply M answer)

private def routeWord (s : Cursor O n T) (cmd : M.In → Execution.Command M.In M.NetQ)
    (w : Word) : Cursor O n T :=
  match M.partyInput.decode w with
  | none => acknowledge s []
  | some x => call M s (cmd x)

def envStep (s : Cursor O n T) (action : EnvAction) : Progress O n T :=
  let s := {s with envLeft := s.envLeft - 1}
  match action with
  | .output b => .done b
  | .send w => .resume {s with next := .side, mail := .message w}
  | .party i w => .resume (routeWord M s (.honestParty i) w)
  | .invalid => .resume (acknowledge s [])

def sideStep (s : Cursor O n T) (action : SideAction) : Cursor O n T :=
  let s := {s with sideLeft := s.sideLeft - 1}
  match action with
  | .send w => {s with next := .environment, mail := .message w}
  | .party i w => routeWord M s (.corruptParty i) w
  | .schedule w =>
    match M.networkQuery.decode w with
    | none => acknowledge s []
    | some q => call M s (.network q)
  | .program w =>
    match M.writes.bind (fun codec => codec.decode w) with
    | none => acknowledge s []
    | some ⟨a,b⟩ => acknowledge {s with table := O.write n s.table a b} [true]
  | .halt => {s with sideLeft := 0, next := .environment, mail := .inactive}
  | .invalid => acknowledge s []

theorem real_program_denied (s : Cursor O n T) (w : Word) (h : M.writes = none) :
    (sideStep M s (.program w)).table = s.table ∧
      (sideStep M s (.program w)).endpoint = s.endpoint := by
  simp [sideStep, h, acknowledge]

/-- A private readout leaves control with the side controller. Only its own
activation budget and incoming mail change. -/
theorem sideStep_private (s : Cursor O n T) (w : Word) :
    sideStep M s (SideAction.decode (false :: true :: w)) =
      {s with sideLeft := s.sideLeft - 1, mail := .reply []} := by
  rw [SideAction.decode_private]
  rfl

theorem program_after_decode (s : Cursor O n T) (codec : Codec (O.Entry n))
    (h : M.writes = some codec) (a : O.Address n) (b : O.Value n a) :
    (sideStep M s (.program (codec.encode ⟨a,b⟩))).table a = b ∧
      (sideStep M s (.program (codec.encode ⟨a,b⟩))).endpoint = s.endpoint := by
  simp [sideStep, h, codec.decode_encode, acknowledge]

/-- Rewriting an existing value returns the regular one-bit write reply
without changing the table, endpoint or active owner. -/
theorem program_current (s : Cursor O n T) (codec : Codec (O.Entry n))
    (h : M.writes = some codec) (a : O.Address n) :
    sideStep M s (.program (codec.encode ⟨a, s.table a⟩)) =
      {s with sideLeft := s.sideLeft - 1, mail := .reply [true]} := by
  have noChange : O.write n s.table a (s.table a) = s.table := by
    funext x
    by_cases atAddress : x = a
    · subst x
      exact O.write_same n s.table a _
    · exact O.write_other n s.table a _ atAddress
  simp [sideStep, h, codec.decode_encode, acknowledge, noChange]

end Scheduling

section Runner

variable {O : Oracle} {n : Nat} {T R : Type} [Fintype R]
variable (Z A : Controller O)

abbrev Joint (Z A : Controller O) (n : Nat) (R : Type) :=
  Z.Memory n × A.Memory n × R

private noncomputable def envOrder :
    EuclideanSpace ℂ (Joint Z A n R) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((A.Memory n × R) × Z.Memory n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm _ _)

private noncomputable def sideOrder :
    EuclideanSpace ℂ (Joint Z A n R) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Z.Memory n × R) × A.Memory n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    ⟨fun (z,a,r) => ((z,r),a), fun ((z,r),a) => (z,a,r),
      fun ⟨_,_,_⟩ => rfl, fun ⟨⟨_,_⟩,_⟩ => rfl⟩

noncomputable def envBranch (x : Word) (H : O.Table n) (o : Z.Outcome n x)
    (v : EuclideanSpace ℂ (Joint Z A n R)) : EuclideanSpace ℂ (Joint Z A n R) :=
  (envOrder Z A).symm (Z.branch n x H o (envOrder Z A v))

noncomputable def sideBranch (x : Word) (H : O.Table n) (o : A.Outcome n x)
    (v : EuclideanSpace ℂ (Joint Z A n R)) : EuclideanSpace ℂ (Joint Z A n R) :=
  (sideOrder Z A).symm (A.branch n x H o (sideOrder Z A v))

theorem envBranch_total (x : Word) (H : O.Table n) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    ∑ o, ‖envBranch Z A x H o v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [envBranch, LinearIsometryEquiv.norm_map]
  rw [Controller.branch_total, LinearIsometryEquiv.norm_map]

theorem sideBranch_total (x : Word) (H : O.Table n) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    ∑ o, ‖sideBranch Z A x H o v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp only [sideBranch, LinearIsometryEquiv.norm_map]
  rw [Controller.branch_total, LinearIsometryEquiv.norm_map]

@[expose] def Cursor.rank (s : Cursor O n T) : Nat :=
  2 * s.envLeft + s.sideLeft + if s.next = .side then 1 else 0

theorem envStep_rank (M : Endpoint O n T) (s : Cursor O n T) (act : EnvAction)
    (owner : s.next = .environment) (left : s.envLeft ≠ 0) {t : Cursor O n T}
    (h : envStep M s act = .resume t) : t.rank < s.rank := by
  cases act with
  | output b => simp [envStep] at h
  | send w =>
    cases h
    simp [Cursor.rank, owner]
    omega
  | party i w =>
    cases h
    cases decoded : M.partyInput.decode w <;>
      simp [routeWord, decoded, call, acknowledge, Cursor.rank, owner] <;> omega
  | invalid =>
    cases h
    simp [acknowledge, Cursor.rank, owner]
    omega

theorem sideStep_rank (M : Endpoint O n T) (s : Cursor O n T) (act : SideAction)
    (owner : s.next = .side) (left : s.sideLeft ≠ 0) : (sideStep M s act).rank < s.rank := by
  cases act <;> simp only [sideStep]
  · unfold routeWord
    split <;> simp [call, acknowledge, Cursor.rank, owner] <;> omega
  · simp [Cursor.rank, owner]
  · split <;> simp [call, acknowledge, Cursor.rank, owner] <;> omega
  · split <;> simp [acknowledge, Cursor.rank, owner] <;> omega
  · simp [Cursor.rank, owner]
  · simpa [acknowledge, Cursor.rank, owner] using Nat.pos_of_ne_zero left

/-- Observe the bit actually emitted by Z. Exhausting Z's own clock counts
as zero. A halted or exhausted side controller returns control and an
inactive notice. The environment never receives the side program's counter.
An endpoint abort or delivery leaves both activation and oracle ports live. -/
noncomputable def accept (M : Endpoint O n T) (publicSetup : Word)
    (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R)) : ℝ :=
  match owner : s.next with
  | .environment =>
    if _left : s.envLeft = 0 then 0 else
      let x := Z.read n (frame publicSetup s.mail)
      ∑ o, let v' := envBranch Z A x s.table o v
        match h : envStep M s (EnvAction.decode (List.ofFn o)) with
        | .done b => if b then ‖v'‖ ^ 2 else 0
        | .resume t => accept M publicSetup t v'
  | .side =>
    if _left : s.sideLeft = 0 then
      accept M publicSetup {s with next := .environment, mail := .inactive} v
    else
      let x := A.read n (frame publicSetup s.mail)
      ∑ o, let v' := sideBranch Z A x s.table o v
        accept M publicSetup (sideStep M s (SideAction.decode (List.ofFn o))) v'
termination_by s.rank
decreasing_by
  · exact envStep_rank M s _ owner _left h
  · simp [Cursor.rank, owner]
  · exact sideStep_rank M s _ owner _left

/-- One scheduled environment activation, with complete conditional state
and the current table retained in every continuing branch. -/
theorem accept_environment (M : Endpoint O n T) (pub : Word)
    (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R)) (owner : s.next = .environment) :
    accept Z A M pub s v = if s.envLeft = 0 then 0 else
      let x := Z.read n (frame pub s.mail)
      ∑ o, let v' := envBranch Z A x s.table o v
        match envStep M s (EnvAction.decode (List.ofFn o)) with
        | .done b => if b then ‖v'‖ ^ 2 else 0
        | .resume t => accept Z A M pub t v' := by
  rw [accept.eq_1]
  split
  · by_cases left : s.envLeft = 0
    · simp [left]
    · simp only [left, ↓reduceIte, ↓reduceDIte]
      apply Finset.sum_congr rfl
      intro o _
      cases envStep M s (EnvAction.decode (List.ofFn o)) <;> rfl
  · rename_i other
    rw [owner] at other
    cases other

/-- One scheduled side activation, including return to the environment if
the side clock is exhausted. Program writes are retained by `sideStep`. -/
theorem accept_side (M : Endpoint O n T) (pub : Word)
    (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R)) (owner : s.next = .side) :
    accept Z A M pub s v = if s.sideLeft = 0 then
      accept Z A M pub {s with next := .environment, mail := .inactive} v
    else
      let x := A.read n (frame pub s.mail)
      ∑ o, accept Z A M pub (sideStep M s (SideAction.decode (List.ofFn o))) (sideBranch Z A x s.table o v) := by
  rw [accept.eq_1]
  split
  · rename_i other
    rw [owner] at other
    cases other
  · by_cases left : s.sideLeft = 0 <;> simp [left]

set_option maxHeartbeats 1000000 in
theorem accept_bounds (M : Endpoint O n T) (pub : Word)
    (s : Cursor O n T) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    0 ≤ accept Z A M pub s v ∧ accept Z A M pub s v ≤ ‖v‖ ^ 2 := by
  refine accept.induct Z A M pub
    (fun s v => 0 ≤ accept Z A M pub s v ∧ accept Z A M pub s v ≤ ‖v‖ ^ 2)
    ?_ ?_ ?_ ?_ s v
  · intro s v owner left
    simp [accept_environment Z A M pub s v owner, left]
  · intro s v owner left x ih
    let score (o : Z.Outcome n x) :=
      let v' := envBranch Z A x s.table o v
      match envStep M s (EnvAction.decode (List.ofFn o)) with
      | .done b => if b then ‖v'‖ ^ 2 else 0
      | .resume t => accept Z A M pub t v'
    have bound (o : Z.Outcome n x) : 0 ≤ score o ∧ score o ≤ ‖envBranch Z A x s.table o v‖ ^ 2 := by
      cases h : envStep M s (EnvAction.decode (List.ofFn o)) with
      | done b => cases b <;> simp [score, h]
      | resume t => simpa only [score, h] using ih o t h
    simp only [accept_environment Z A M pub s v owner, left, ↓reduceIte]
    change 0 ≤ (∑ o, score o) ∧ (∑ o, score o) ≤ _
    exact ⟨Finset.sum_nonneg (fun o _ => (bound o).1),
      (Finset.sum_le_sum fun o _ => (bound o).2).trans_eq (envBranch_total Z A x s.table v)⟩
  · intro s v owner left ih
    simpa only [accept_side Z A M pub s v owner, left, ↓reduceIte] using ih
  · intro s v owner left x ih
    simp only [accept_side Z A M pub s v owner, left, ↓reduceIte]
    exact ⟨Finset.sum_nonneg (fun o _ => (ih o).1),
      (Finset.sum_le_sum fun o _ => (ih o).2).trans_eq (sideBranch_total Z A x s.table v)⟩

end Runner

section Auxiliary

variable {O : Oracle} {n : Nat} {R : Type} [Fintype R]
variable (Z A S : Controller O)

/-- Extend the side's register by fresh zero wires in the ideal run. The
same supplied joint state is used in both worlds, including its reference. -/
noncomputable def padAuxiliary (h : A.workspace n ≤ S.workspace n)
    (v : EuclideanSpace ℂ (Joint Z A n R)) : EuclideanSpace ℂ (Joint Z S n R) :=
  let old := sideOrder Z A v
  let e := Fin.castLEEmb h
  (sideOrder Z S).symm <| WithLp.toLp 2 fun ((z,r),a) =>
    embedState e (fun _ => false) (ClassicalPort.residual (z,r) old) a

theorem padAuxiliary_norm (h : A.workspace n ≤ S.workspace n)
    (v : EuclideanSpace ℂ (Joint Z A n R)) : ‖padAuxiliary Z A S h v‖ = ‖v‖ := by
  let old := sideOrder Z A v
  let wide : EuclideanSpace ℂ ((Z.Memory n × R) × S.Memory n) :=
    WithLp.toLp 2 fun ((z,r),a) =>
      embedState (Fin.castLEEmb h) (fun _ => false) (ClassicalPort.residual (z,r) old) a
  have measure : ‖wide‖ ^ 2 = ‖old‖ ^ 2 := by
    calc
      _ = ∑ zr, ‖ClassicalPort.residual zr wide‖ ^ 2 := (ClassicalPort.sum_weight wide).symm
      _ = ∑ zr, ‖ClassicalPort.residual zr old‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro zr _
        change ‖embedState (Fin.castLEEmb h) (fun _ => false)
          (ClassicalPort.residual zr old)‖ ^ 2 = _
        rw [LinearIsometry.norm_map]
      _ = _ := ClassicalPort.sum_weight old
  change ‖(sideOrder Z S).symm wide‖ = ‖v‖
  rw [LinearIsometryEquiv.norm_map, ← (sideOrder Z A (R := R)).norm_map v]
  nlinarith only [measure, norm_nonneg wide, norm_nonneg old]

end Auxiliary

/-- An honest classical computation can make individual reads. Its
continuation receives only the answer to the requested address. -/
inductive Reads (O : Oracle) (n : Nat) (α : Type) where
  | done (value : α)
  | lookup (address : O.Address n) (next : O.Value n address → Reads O n α)

def Reads.run {O : Oracle} {n : Nat} {α : Type} (table : O.Table n) : Reads O n α → α
  | .done a => a
  | .lookup x next => (next (table x)).run table

structure OracleRoutines (O : Oracle) (n : Nat) {K : Type} (P : Real.Primitives K) where
  address : K → O.Address n
  decodeKey : ∀ k, O.Value n (address k) → K
  prove : Real.Branches K → Real.Branches K → Real.Branches P.ChallengeCipher →
    P.Challenge → Real.Branches P.ChallengeCoins → P.ProofCoins → Reads O n P.Proof
  verify : Real.Branches K → Real.Branches K → Real.Branches P.ChallengeCipher →
    P.Proof → Reads O n Bool

/-- Interpret the three oracle-dependent operations against the execution's
one table. The other primitives, their types, and their parameters are fixed
without this table. -/
@[expose] def OracleRoutines.bind {O : Oracle} {n : Nat} {K : Type} {P : Real.Primitives K}
    (Q : OracleRoutines O n P) (table : O.Table n) : Real.Primitives K :=
  { P with
    H := fun k => Q.decodeKey k (table (Q.address k))
    prove := fun t ks cs c coins tape => (Q.prove t ks cs c coins tape).run table
    verify := fun t ks cs p => (Q.verify t ks cs p).run table }

/-- Protocol data shared by the worlds before the environment chooses an
input. `primitives` supplies the types and non-oracle operations; its hash,
prover and verifier fields are replaced by `routines` in the experiment. -/
structure Instance (O : Oracle) where
  Public : Nat → Type
  K : Nat → Type
  group : ∀ n, AddCommGroup (K n)
  eqKey : ∀ n, DecidableEq (K n)
  setup : ∀ n, ProbComp (Public n)
  encodeSetup : ∀ n, Public n ↪ Word
  primitives : ∀ n, Public n → Real.Primitives (K n)
  eqChallenge : ∀ n pub, DecidableEq (primitives n pub).Challenge
  routines : ∀ n pub, OracleRoutines O n (primitives n pub)
  tapes : ∀ n pub, ProbComp
    (Real.ReceiverTape (primitives n pub) × Real.SenderTape (primitives n pub))
  partyInput : ∀ n pub, Codec (Ideal.Input (primitives n pub).Message)
  partyOutput : ∀ n pub, Codec (Ideal.Output (primitives n pub).Message)
  realQuery : ∀ n pub, Codec (Network.Query (primitives n pub))
  realReply : ∀ n pub, Codec (Network.Reply (primitives n pub))
  idealQuery : Codec Ideal.Schedule
  idealReply : Codec Ideal.Readiness
  program : ∀ n, Codec (O.Entry n)

namespace OracleRoutines

variable {O : Oracle} {n : Nat} {K : Type} {P : Real.Primitives K}
variable (Q : OracleRoutines O n P) (H : O.Table n)

def receiverTape (ρ : Real.ReceiverTape P) : Real.ReceiverTape (Q.bind H) :=
  ⟨ρ.secret, ρ.error, ρ.opposite⟩

def senderTape (σ : Real.SenderTape P) : Real.SenderTape (Q.bind H) :=
  ⟨σ.challenge, σ.challengeCoins, σ.proofCoins, σ.messageCoins⟩

def realQuery : Network.Query P → Network.Query (Q.bind H)
  | .readSender i => .readSender i
  | .readReceiver i => .readReceiver i
  | .deliverToSender => .deliverToSender
  | .deliverToReceiver => .deliverToReceiver
  | .injectSender (.challenge c p) => .injectSender (.challenge c p)
  | .injectSender (.payloads c) => .injectSender (.payloads c)
  | .injectReceiver (.addresses t) => .injectReceiver (.addresses t)
  | .injectReceiver (.echo x) => .injectReceiver (.echo x)

def realReply : Network.Reply (Q.bind H) → Network.Reply P
  | .senderPacket none => .senderPacket none
  | .senderPacket (some .abort) => .senderPacket (some .abort)
  | .senderPacket (some (.packet (.challenge c p))) => .senderPacket (some (.packet (.challenge c p)))
  | .senderPacket (some (.packet (.payloads c))) => .senderPacket (some (.packet (.payloads c)))
  | .receiverPacket none => .receiverPacket none
  | .receiverPacket (some (.addresses t)) => .receiverPacket (some (.addresses t))
  | .receiverPacket (some (.echo x)) => .receiverPacket (some (.echo x))
  | .ok => .ok
  | .unavailable => .unavailable
  | .denied => .denied

def command : Execution.Command (Ideal.Input P.Message) (Network.Query P) →
    Execution.Command (Ideal.Input (Q.bind H).Message) (Network.Query (Q.bind H))
  | .honestParty i x => .honestParty i x
  | .corruptParty i x => .corruptParty i x
  | .network q => .network (Q.realQuery H q)

def reply : Execution.Reply (Ideal.Output (Q.bind H).Message) (Network.Reply (Q.bind H)) →
    Execution.Reply (Ideal.Output P.Message) (Network.Reply P)
  | .party out => .party out
  | .network r => .network (Q.realReply H r)

end OracleRoutines

namespace Instance

variable {O : Oracle} (I : Instance O) (n : Nat) (C : Finset (Fin 2)) (pub : I.Public n)

def publicWord : Word := decide ((0 : Fin 2) ∈ C) :: decide ((1 : Fin 2) ∈ C) :: I.encodeSetup n pub

@[expose] def real (H : O.Table n) : Endpoint O n (Network.State ((I.routines n pub).bind H)) :=
  let P := I.primitives n pub
  let Q := I.routines n pub
  letI := I.group n
  letI := I.eqKey n
  letI : DecidableEq (Q.bind H).Challenge := I.eqChallenge n pub
  { In := Ideal.Input P.Message
    Out := Ideal.Output P.Message
    NetQ := Network.Query P
    NetR := Network.Reply P
    partyInput := I.partyInput n pub
    partyOutput := I.partyOutput n pub
    networkQuery := I.realQuery n pub
    networkReply := I.realReply n pub
    route := fun s q => Prod.map (Q.reply H) id (Execution.real (Q.bind H) C s (Q.command H q))
    writes := none }

@[expose] def ideal : Endpoint O n (Ideal.State (I.primitives n pub).Message) where
  In := Ideal.Input (I.primitives n pub).Message
  Out := Ideal.Output (I.primitives n pub).Message
  NetQ := Ideal.Schedule
  NetR := Ideal.Readiness
  partyInput := I.partyInput n pub
  partyOutput := I.partyOutput n pub
  networkQuery := I.idealQuery
  networkReply := I.idealReply
  route := Execution.ideal (I.primitives n pub).Message C
  writes := some (I.program n)

/-- The real endpoint starts with the native machine's two private tapes.
The shared setup fixes their law before any input arrives. -/
def realTapes (H : O.Table n) : ProbComp
    (Real.ReceiverTape ((I.routines n pub).bind H) × Real.SenderTape ((I.routines n pub).bind H)) :=
  let Q := I.routines n pub
  (fun (ρ,σ) => (Q.receiverTape H ρ, Q.senderTape H σ)) <$> I.tapes n pub

theorem real_route_native (H : O.Table n)
    (s : Network.State ((I.routines n pub).bind H))
    (q : Execution.Command (Ideal.Input (I.primitives n pub).Message)
      (Network.Query (I.primitives n pub))) :
    letI := I.group n
    letI := I.eqKey n
    let Q := I.routines n pub
    let P := Q.bind H
    letI : DecidableEq P.Challenge := I.eqChallenge n pub
    Prod.map (Q.reply H) id <$> Execution.native (Network.protocol P (fun _ => I.realTapes n pub H)) n C s
      (Q.command H q) = pure ((I.real n C pub H).route s q) := by
  dsimp only
  erw [@Execution.native_real_step (I.K n) (I.group n) (I.eqKey n)
    ((I.routines n pub).bind H) (I.eqChallenge n pub)]
  rfl

theorem ideal_route_native (s : Ideal.State (I.primitives n pub).Message)
    (q : Execution.Command (Ideal.Input (I.primitives n pub).Message) Ideal.Schedule) :
    Execution.native (Ideal.functionality (I.primitives n pub).Message).toProtocol n C s q =
      pure ((I.ideal n C pub).route s q) :=
  Execution.native_ideal_step _ n C s q

private noncomputable def average {α : Type} (d : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' a, d a * f a

private theorem average_le_one {α : Type} (d : PMF α) (f : α → ℝ≥0∞) (h : ∀ a, f a ≤ 1) :
    average d f ≤ 1 := by
  calc
    average d f ≤ ∑' a, d a * 1 := by
      apply tsum_le_tsum
      intro a
      change d a * f a ≤ d a * 1
      gcongr
      exact h a
    _ = 1 := by simp [PMF.tsum_coe]

section Experiments

variable (Z A : Controller O) {R : Type} [Fintype R]

/-- Setup, the uniform table and the real tapes are sampled after the
initial joint state is supplied. Only setup enters the public input. -/
noncomputable def realAccept (v : EuclideanSpace ℂ (Joint Z A n R)) : ℝ :=
  (average (I.setup n).eval fun pub => average (O.sample n) fun H =>
    average (I.realTapes n pub H).eval fun tapes =>
      ENNReal.ofReal (accept Z A (I.real n C pub H) (I.publicWord n C pub)
        { endpoint := Network.initial tapes
          table := H
          envLeft := Z.activations.eval n
          sideLeft := A.activations.eval n } v)).toReal

/-- The ideal endpoint consumes the same honest inputs through the same
party codec. The simulator holds the scheduler and entry-write ports. -/
noncomputable def idealAccept (v : EuclideanSpace ℂ (Joint Z A n R)) : ℝ :=
  (average (I.setup n).eval fun pub => average (O.sample n) fun H =>
    ENNReal.ofReal (accept Z A (I.ideal n C pub) (I.publicWord n C pub)
      { endpoint := Ideal.initial (I.primitives n pub).Message C
        table := H
        envLeft := Z.activations.eval n
        sideLeft := A.activations.eval n } v)).toReal

theorem realAccept_probability (v : EuclideanSpace ℂ (Joint Z A n R)) (unit : ‖v‖ = 1) :
    0 ≤ I.realAccept n C Z A v ∧ I.realAccept n C Z A v ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold realAccept
  apply ENNReal.toReal_le_of_le_ofReal zero_le_one
  rw [ENNReal.ofReal_one]
  refine average_le_one _ _ fun pub => average_le_one _ _ fun H => average_le_one _ _ fun tapes => ?_
  have h := (accept_bounds Z A (I.real n C pub H) (I.publicWord n C pub)
    { endpoint := Network.initial tapes, table := H
      envLeft := Z.activations.eval n, sideLeft := A.activations.eval n } v).2
  rw [unit, one_pow] at h
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h

theorem idealAccept_probability (v : EuclideanSpace ℂ (Joint Z A n R)) (unit : ‖v‖ = 1) :
    0 ≤ I.idealAccept n C Z A v ∧ I.idealAccept n C Z A v ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold idealAccept
  apply ENNReal.toReal_le_of_le_ofReal zero_le_one
  rw [ENNReal.ofReal_one]
  refine average_le_one _ _ fun pub => average_le_one _ _ fun H => ?_
  have h := (accept_bounds Z A (I.ideal n C pub) (I.publicWord n C pub)
    { endpoint := Ideal.initial (I.primitives n pub).Message C, table := H
      envLeft := Z.activations.eval n, sideLeft := A.activations.eval n } v).2
  rw [unit, one_pow] at h
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h

end Experiments

end Instance

/-- Computational realization in the classical-word, single-session
local-QROM model. A fixed online simulator serves every independently
scheduled environment and allowed static corruption. The negligible bound
may depend on the environment program and is uniform over corruption sets,
parameters and the setup-independent auxiliary state. -/
def Realizes {O : Oracle} (I : Instance O) : Prop :=
  ∀ A : Controller O, ∃ (S : Controller O) (room : ∀ n, A.workspace n ≤ S.workspace n),
    ∀ Z : Controller O, ∃ ε : Nat → ℝ≥0, Cslib.Crypto.Negligible ε ∧
      ∀ (n : Nat) (C : Finset (Fin 2)), C.card ≤ 1 →
        ∀ (R : Type) [Fintype R] (v : EuclideanSpace ℂ (Joint Z A n R)), ‖v‖ = 1 →
          |I.realAccept n C Z A v - I.idealAccept n C Z S (padAuxiliary Z A S (room n) v)| ≤ ε n

end EchoOT.LocalUC
