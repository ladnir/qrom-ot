import EchoOT.BatchOT.Global.Programmable
import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup

/-! # Canonical public encodings for the shared global hash -/

noncomputable section

/-- A finite session namespace with an explicit, reversible public encoding.
The same code is used on the setup and in the execution of the reductions. -/
class EchoOT.BatchOT.Global.Session (Sid : Type) extends Fintype Sid where
  wire : Cslib.Crypto.Protocols.UC.Quantum.BitCode Sid

namespace EchoOT.BatchOT.Global.GlobalLayout
open Cslib.Quantum EchoOT.BatchOTq SessionRouting FourPort Programmable

variable {P : Params} {Sid : Type} [Session Sid]

/-- The address encodes both the SID and the entire port address, including the port tag. -/
abbrev Address (P : Params) (Sid : Type) := Sid × (Σ h : HashPort, Word (h.inputBits P))


open Cslib.Crypto.Protocols.UC.Quantum (BitCode)

/-- All four port tags occupy two bits. -/
def portIndex : HashPort ≃ Fin 4 where
  toFun
    | .main => 0
    | .bind => 1
    | .first => 2
    | .challenge => 3
  invFun i := ![HashPort.main, .bind, .first, .challenge] i
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The session code, a two-bit tag and the selected port's address,
zero padded to the widest of the four ports. -/
instance addressPortCode (P : Params) (Sid : Type) [Session Sid] :
    PortCode (Address P Sid) :=
  ⟨BitCode.prod (Session.wire (Sid := Sid))
    (BitCode.taggedBy portIndex (fun h => BitCode.bits (h.inputBits P)))⟩

def addressBits (P : Params) (Sid : Type) [Session Sid] : ℕ := bits (Address P Sid)
def answerBits (P : Params) : ℕ := max P.w (max P.wb (bits P.Seed))

def encode (s : Sid) (h : HashPort) (x : Word (h.inputBits P)) : Word (addressBits P Sid) :=
  code (Address P Sid) (s,⟨h,x⟩)

private theorem output_le (h : HashPort) : h.outputBits P ≤ answerBits P := by
  cases h <;> simp [HashPort.outputBits, answerBits, le_max_iff]

/-- A fixed large enough answer word puts each port's answer on a prefix. -/
def layout (P : Params) (Sid : Type) [Session Sid] :
    Layout P Sid (addressBits P Sid) (answerBits P) where
  decode x := (decode (Address P Sid) x).map (fun p => (p.1,p.2.1))
  address h x :=
    match decode (Address P Sid) x with
    | none => 0
    | some (_,⟨k,u⟩) => if e : k = h then e ▸ u else 0
  extra h := answerBits P - h.outputBits P
  wires h := finCongr (by have := output_le (P := P) h; omega)

@[simp] theorem decode_encode (s : Sid) (h : HashPort) (x : Word (h.inputBits P)) :
    (layout P Sid).decode (encode s h x) = some (s,h) := by
  simp [layout, encode]

@[simp] theorem address_encode (s : Sid) (h : HashPort) (x : Word (h.inputBits P)) :
    (layout P Sid).address h (encode s h x) = x := by
  simp [layout,encode]

def pad (h : HashPort) (y : Word (h.outputBits P)) : Word (answerBits P) :=
  Fin.append y (0 : Word ((layout P Sid).extra h)) ∘ ((layout P Sid).wires h).symm

theorem answer_encode (st : State P Sid) (s : Sid) (h : HashPort) (x : Word (h.inputBits P)) :
    answer (layout P Sid) st (encode s h x) = pad (Sid := Sid) h (portAnswer (st.tables s) h x) := by
  simp [answer,pad]

def bindAddress (s : Sid) (x : P.Packet) : Word (addressBits P Sid) :=
  encode s .bind (code P.Packet x)

theorem answer_bind (st : State P Sid) (s : Sid) (x : P.Packet) :
    answer (layout P Sid) st (bindAddress s x) =
      pad (Sid := Sid) .bind (bitVecEquiv P.wb ((st.tables s).bind x)) := by
  unfold bindAddress
  erw [answer_encode]
  simp [portAnswer,bindFun]

variable [DecidableEq Sid]

theorem answer_bind_after (st : State P Sid) (s : Sid) (x : P.Packet) (v : BitVec P.wb)
    (registered : st.registered s = some .receiver) (fresh : st.spent s = false) :
    answer (layout P Sid) (program st s (.receiver x v)).2 (bindAddress s x) =
      pad (Sid := Sid) .bind (bitVecEquiv P.wb v) := by
  rw [answer_bind, program_at st s (.receiver x v) registered fresh]
  simp [Batch.apply]

theorem answer_bind_other_session (st : State P Sid) (s t : Sid) (c : Batch P)
    (x : P.Packet) (h : t ≠ s) :
    answer (layout P Sid) (program st s c).2 (bindAddress t x) =
      answer (layout P Sid) st (bindAddress t x) := by
  rw [answer_bind, answer_bind, program_scope st s t c h]

theorem answer_bind_other_packet (st : State P Sid) (s : Sid) (x y : P.Packet) (v : BitVec P.wb)
    (registered : st.registered s = some .receiver) (fresh : st.spent s = false) (h : y ≠ x) :
    answer (layout P Sid) (program st s (.receiver x v)).2 (bindAddress s y) =
      answer (layout P Sid) st (bindAddress s y) := by
  rw [answer_bind, answer_bind, program_at st s (.receiver x v) registered fresh]
  simp [receiver_bind_other,h]

omit [DecidableEq Sid] in
/-- The port value survives zero padding in the global answer register. -/
theorem pad_injective (h : HashPort) : Function.Injective (pad (P := P) (Sid := Sid) h) := by
  intro u v e
  funext i
  have hEq := congrFun e
    ((layout P Sid).wires h (Fin.castAdd ((layout P Sid).extra h) i))
  simpa [pad, Fin.append_left] using hEq

/-- The public basis query on a canonical bind address and a zero answer register. -/
def bindBasisRead (st : State P Sid) (s : Sid) (x : P.Packet) : Word (answerBits P) :=
  xorOutput (xorMap (answer (layout P Sid) st) (Fin.append (bindAddress s x) 0))

omit [DecidableEq Sid] in
theorem bindBasisRead_before (st : State P Sid) (s : Sid) (x : P.Packet) :
    bindBasisRead st s x = pad (Sid := Sid) .bind (bitVecEquiv P.wb ((st.tables s).bind x)) := by
  simp [bindBasisRead, xorMap, answer_bind]

theorem bindBasisRead_after (st : State P Sid) (s : Sid) (x : P.Packet) (v : BitVec P.wb)
    (registered : st.registered s = some .receiver) (fresh : st.spent s = false) :
    bindBasisRead (program st s (.receiver x v)).2 s x =
      pad (Sid := Sid) .bind (bitVecEquiv P.wb v) := by
  rw [bindBasisRead_before, program_at_tables st s (.receiver x v) registered fresh,
    receiver_bind_written]

/-- A strictly changed bind cell gives distinct pre- and post-write public basis readouts. -/
theorem bindBasisRead_changes (st : State P Sid) (s : Sid) (x : P.Packet) (v : BitVec P.wb)
    (registered : st.registered s = some .receiver) (fresh : st.spent s = false)
    (changed : (st.tables s).bind x ≠ v) :
    bindBasisRead st s x ≠ bindBasisRead (program st s (.receiver x v)).2 s x := by
  rw [bindBasisRead_before, bindBasisRead_after st s x v registered fresh]
  exact fun e => changed ((bitVecEquiv P.wb).injective (pad_injective .bind e))

/-- The stock global setup with the canonical layout and exact table law at each parameter. -/
abbrev canonicalSetup (P : Params) (Sid : Type) [Session Sid] [DecidableEq Sid]
    [Nonempty P.Table] [Nonempty P.Seed] :
    Cslib.Crypto.Protocols.UC.Quantum.QGlobalSetup
      (fun _ => Lend P Sid (addressBits P Sid) (answerBits P)) (Spec P Sid) :=
  fun _ => resource (layout P Sid) (independentTables P Sid)

end EchoOT.BatchOT.Global.GlobalLayout
