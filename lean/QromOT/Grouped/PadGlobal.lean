module

public import QromOT.Grouped.PadComparison
public import QromOT.Grouped.Native
public import QromOT.Grouped.Program

/-! # Seed-pad cells in the authenticated global oracle -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open PadSwap (Word)

variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid]
  (E : S.Encoding Sid) (sid : Sid) (st : State Sid S.Value)

def decodePad (u : Word E.address.width) : Option ((S.G × S.A) × P.L) :=
  match E.address.dec u with
  | some (s, ⟨.pad, i, a, z⟩) => if s = sid then some ((i,a),z) else none
  | _ => none

def encPad (j : S.G × S.A) (z : P.L) (v : S.I → P.L) :=
  E.answer ⟨.pad,j.1,j.2,z⟩ v

def localTable (x : S.Address) : S.Value x := st.lookup (sid,x)

def pads (j : S.G × S.A) (z : P.L) := pad (localTable sid st) j.1 j.2 z

/-- Replace the target pad slice by zero in the residual answer. In
particular it is unnecessary to give a caller the hidden pad slice. -/
def rest (u : Word E.address.width) : Word E.width :=
  if (E.decodePad sid u).isSome then 0 else st.answer E.answer E.address.dec u

theorem answer_eq :
    st.answer E.answer E.address.dec =
      PadSwap.answer (E.decodePad sid) E.encPad (pads sid st) (E.rest sid st) := by
  funext u
  unfold PadSwap.answer rest decodePad
  cases he : E.address.dec u with
  | none => rfl
  | some p =>
    obtain ⟨s,d,x⟩ := p
    cases d <;> try rfl
    obtain ⟨i,a,z⟩ := x
    by_cases h : s = sid
    · subst s
      simp only [↓reduceIte]
      exact State.answer_some E.answer st he
    · simp [h]

def writeDigest (L : S.Body) (h : BitVec P.wb) : State Sid S.Value :=
  (st.program (.component (⟨sid,none⟩ : Position Sid 2)) [⟨⟨.bind,L⟩,h⟩]).2

theorem local_write (L : S.Body) (h : BitVec P.wb) :
    localTable sid (writeDigest sid st L h) = install (localTable sid st) L h := by
  funext x
  unfold localTable writeDigest install
  rw [State.lookup_program]
  by_cases e : x = (⟨.bind,L⟩ : S.Address)
  · subst x; simp
  · simp [e]

theorem pads_write (L : S.Body) (h : BitVec P.wb) :
    pads sid (writeDigest sid st L h) = pads sid st := by
  funext j z
  unfold pads pad
  rw [local_write, install_other _ _ _ (d := .pad) (by decide)]

theorem local_foreign (other : Sid) (ho : sid ≠ other)
    (w : Cslib.Crypto.Protocols.UC.ProgrammableRO.Writes S.Value) :
    localTable sid (st.program (.component (⟨other,none⟩ : Position Sid 2)) w).2 =
    localTable sid st := by
  funext x
  simp [localTable, State.lookup_program, ho]

end QromOT.BatchOT.Grouped.Shape.Encoding
