import QromOT.Global.Oracle.GlobalLayout
import CslibFrontier.Crypto.Protocols.UC.Quantum.RoutingAccounting

/-! # The authenticated global oracle for batch OT

The historical public layout encodes a session and a tagged port word. The
resource decodes that word again at the selected port. Its random table and
programming batches contain typed entries, including the dependent main values.
Neither a public query nor a write batch can select its own authenticated origin.
-/

noncomputable section

namespace QromOT.BatchOT.Global.AuthenticatedLayout

open QromOT.BatchOTq Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside Stamped outside)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO
open SessionRouting (Word)

/-- The native input type at each of the four hash ports. -/
abbrev Input (P : Params) : HashPort → Type
  | .main => P.Addr
  | .bind => P.Packet
  | .first => P.Flight1
  | .challenge => FS.Digests P

/-- The main value type depends on the actual main-table address. -/
abbrev Output (P : Params) : (h : HashPort) → Input P h → Type
  | .main, x => P.Val x
  | .bind, _ => BitVec P.wb
  | .first, _ => BitVec P.wb
  | .challenge, _ => P.Seed

instance (P : Params) (h : HashPort) : Fintype (Input P h) := by cases h <;> infer_instance
instance (P : Params) (h : HashPort) : DecidableEq (Input P h) := by cases h <;> infer_instance

/-- The tag and its native typed address. The session is a separate index. -/
abbrev Key (P : Params) := Σ h : HashPort, Input P h

/-- The native answer for a tagged key, before encoding or padding. -/
abbrev Value {P : Params} (x : Key P) := Output P x.1 x.2

instance {P : Params} (x : Key P) : Fintype (Value x) := by
  rcases x with ⟨h, x⟩
  cases h <;> infer_instance

instance {P : Params} [Nonempty P.Table] [Nonempty P.Seed] (x : Key P) : Nonempty (Value x) := by
  rcases x with ⟨h, x⟩
  cases h
  · exact ⟨(Classical.choice ‹Nonempty P.Table›) x⟩
  · exact ⟨0⟩
  · exact ⟨0⟩
  · infer_instance

/-- The names of the four native ports in the routing schedule. -/
def portTag : HashPort → Fin 4
  | .main => 0
  | .bind => 1
  | .first => 2
  | .challenge => 3

/-- A target cell uses the port selected by its public tag. -/
def tag {P : Params} (x : Key P) : Fin 4 := portTag x.1

variable {P : Params} {Sid : Type} [Session Sid]

private def encodeInput : (h : HashPort) → Input P h → Word (h.inputBits P)
  | .main => code P.Addr
  | .bind => code P.Packet
  | .first => code P.Flight1
  | .challenge => code (FS.Digests P)

private def decodeInput : (h : HashPort) → Word (h.inputBits P) → Option (Input P h)
  | .main => decode P.Addr
  | .bind => decode P.Packet
  | .first => decode P.Flight1
  | .challenge => decode (FS.Digests P)

/-- Use the same outer word as a native global OT query. -/
def encodeAddress (s : Sid) (x : Key P) : Word (GlobalLayout.addressBits P Sid) :=
  GlobalLayout.encode s x.1 (encodeInput x.1 x.2)

/-- Reject an invalid outer word or an invalid input word at the selected port. -/
def decodeAddress (u : Word (GlobalLayout.addressBits P Sid)) : Option (Sid × Key P) :=
  match decode (GlobalLayout.Address P Sid) u with
  | none => none
  | some (s, ⟨h, w⟩) => (decodeInput (P := P) h w).map fun x => (s, ⟨h, x⟩)

@[simp] theorem decodeAddress_encode (s : Sid) (x : Key P) :
    decodeAddress (encodeAddress s x) = some (s, x) := by
  rcases x with ⟨h, x⟩
  cases h <;> simp [encodeAddress, decodeAddress, GlobalLayout.encode, encodeInput, decodeInput]

private def nativeAnswer : (x : Key P) → Value x ↪ Word (x.1.outputBits P)
  | ⟨.main, x⟩ => Compact.mainEnc P x
  | ⟨.bind, _⟩ => (bitVecEquiv P.wb).toEmbedding
  | ⟨.first, _⟩ => (bitVecEquiv P.wb).toEmbedding
  | ⟨.challenge, _⟩ => code P.Seed

/-- Native port encoding, placed in the same prefix of the global answer word. -/
def encodeAnswer (x : Key P) : Value x ↪ Word (GlobalLayout.answerBits P) :=
  (nativeAnswer x).trans
    ⟨GlobalLayout.pad (Sid := Sid) x.1, GlobalLayout.pad_injective (Sid := Sid) x.1⟩

/-- The native four-table representation at every session, viewed as one typed table. -/
def readTables (T : Sid → FixedTables.Tables P) : (p : Sid × Key P) → Value p.2
  | (s, ⟨.main, x⟩) => (T s).main x
  | (s, ⟨.bind, x⟩) => (T s).bind x
  | (s, ⟨.first, x⟩) => (T s).first x
  | (s, ⟨.challenge, x⟩) => (T s).challenge x

omit [Session Sid] in
private theorem portAnswer_native (T : Sid → FixedTables.Tables P) (s : Sid) (h : HashPort)
    (w : Word (h.inputBits P)) :
    Programmable.portAnswer (T s) h w =
      (decodeInput h w).elim 0 (fun x => nativeAnswer ⟨h, x⟩ (readTables T (s, ⟨h, x⟩))) := by
  cases h <;>
    simp only [Programmable.portAnswer, mainFun, bindFun, FS.onBits, decodeInput] <;>
    split <;> simp_all [nativeAnswer, readTables, Compact.mainEnc, QromOT.BatchOT.Params.gate] <;> rfl

/-- For any native tables, the authenticated evaluator applies exactly the native
global answer, including zero for malformed addresses at either level. -/
theorem answer_native (st : Programmable.State P Sid) :
    (Quantum.ProgrammableRO.State.mk (readTables st.tables) ProgrammableRO.empty).answer
      (encodeAnswer (Sid := Sid)) decodeAddress =
    Programmable.answer (GlobalLayout.layout P Sid) st := by
  funext u
  cases hd : decode (GlobalLayout.Address P Sid) u with
  | none =>
    simp [Quantum.ProgrammableRO.State.answer, decodeAddress,
      Cslib.Quantum.CompressedOracle.typedTableAnswer,
      Programmable.answer, GlobalLayout.layout, hd]
    rfl
  | some q =>
    rcases q with ⟨sid, ⟨h, w⟩⟩
    have houter : (GlobalLayout.layout P Sid).decode u = some (sid, h) := by
      simp [GlobalLayout.layout, hd]
    have hinner : (GlobalLayout.layout P Sid).address h u = w := by
      simp [GlobalLayout.layout, hd]
    rw [Programmable.answer, houter]
    change _ = GlobalLayout.pad (Sid := Sid) h
      (Programmable.portAnswer (st.tables sid) h ((GlobalLayout.layout P Sid).address h u))
    rw [hinner, portAnswer_native]
    cases hh : decodeInput (P := P) h w with
    | none =>
      simp only [Quantum.ProgrammableRO.State.answer, decodeAddress,
        Cslib.Quantum.CompressedOracle.typedTableAnswer, hd, hh, Option.map_none,
        Option.elim_none]
      unfold GlobalLayout.pad
      funext i
      rcases (GlobalLayout.layout P Sid).wires h |>.surjective i with ⟨j, rfl⟩
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp <;> rfl
    | some x =>
      rw [Quantum.ProgrammableRO.State.answer_some _ _ (p := (sid, ⟨h, x⟩))
        (by simp [decodeAddress, hd, hh])]
      rfl

/-- The public evaluation wire width and the empty program-wire bundle. -/
abbrev SetupL (P : Params) (Sid : Type) [Session Sid] (_ : ℕ) :=
  Lend (V := Value (P := P)) (GlobalLayout.addressBits P Sid) (GlobalLayout.answerBits P)

/-- Evaluation has an empty reply and programming replies with one bit. -/
abbrev SetupR (P : Params) := Reply (Value (P := P))

variable [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed]

/-- The same authenticated programmable resource serves the real and ideal executions. -/
abbrev nativeSetup (P : Params) (Sid : Type) [Session Sid] [DecidableEq Sid]
    [Nonempty P.Table] [Nonempty P.Seed] :
    Quantum.QGlobalSetup (fun k => Stamped (Position Sid 2) (SetupL P Sid k))
      (Stamped (Position Sid 2) (SetupR P)) :=
  fun _ => resource 2 (encodeAnswer (Sid := Sid)) decodeAddress

/-- The target's four independent tables and one aggregate foreign table. -/
abbrev routedSetup (target : Sid) :
    Quantum.QGlobalSetup (fun k => Stamped (Position Sid 2) (SetupL P Sid k))
      (Stamped (Position Sid 2) (SetupR P)) :=
  fun _ => Routing.routed target (tag (P := P)) 2 (encodeAnswer (Sid := Sid)) decodeAddress

/-- Replace the shared oracle by the routed experiment in native authenticated
execution, with the original environment, setup origins and activation schedule. -/
theorem exec_eq {In Out NQ NR AQ AR : Type} {O : ℕ → Type}
    [∀ k, Quantum.Wires (O k)] {LP : ℕ → Fin 2 × In → Type}
    {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type} (target : Sid)
    (π : Quantum.QGlobalProtocol 2 In Out NQ NR
      (fun k => Inside (held target 2) (SetupL P Sid k))
      (Inside (held target 2) (SetupR P)) O LP LN)
    (A : Quantum.GlobalPort.ScopedAdv 2 (held target 2) Position.party In Out NQ NR AQ AR
      (SetupL P Sid) (SetupR P) LP LN LA) (C : Finset (Fin 2))
    (Z : Quantum.QGlobalEnvironment 2 In Out AQ AR
      (fun k => Inside (outside (held target 2) Position.party C) (SetupL P Sid k))
      (Inside (outside (held target 2) Position.party C) (SetupR P)) LP LA)
    (k : ℕ) (z : List Bool) :
    Quantum.GlobalPort.exec (routedSetup (P := P) target) π A C Z k z =
      Quantum.GlobalPort.exec (nativeSetup P Sid) π A C Z k z :=
  Routing.exec_eq target (tag (P := P)) 2 (encodeAnswer (Sid := Sid)) decodeAddress π A C Z k z

omit [Session Sid] [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed]

/-- Any of the four native targets, or the single foreign port, is called once per
public evaluation on a stamped path. Writes are charged separately. -/
theorem count_port (xs : List (Routing.Event Sid 2 (Value (P := P)))) (j : Option HashPort) :
    (xs.flatMap fun e => Routing.ports (domains := 4) e.2).count (j.map portTag) = Routing.reads xs :=
  Routing.calls xs (j.map portTag)

/-- The public query budget and a reduction's additional internal queries add per port. -/
theorem count_port_le (xs : List (Routing.Event Sid 2 (Value (P := P))))
    (j : Option HashPort) (internal : List (Routing.Port 4)) {Q I : ℕ}
    (hQ : Routing.reads xs ≤ Q) (hI : internal.count (j.map portTag) ≤ I) :
    ((xs.flatMap fun e => Routing.ports (domains := 4) e.2) ++ internal).count (j.map portTag) ≤ Q + I :=
  Routing.calls_le xs (j.map portTag) internal hQ hI

end QromOT.BatchOT.Global.AuthenticatedLayout
