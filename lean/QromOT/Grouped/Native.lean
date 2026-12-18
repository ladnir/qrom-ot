module

public import QromOT.Grouped.Schedule
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ProgrammingWrapper
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleLayout

/-! # Native authenticated global execution for grouped batch OT -/

@[expose] public noncomputable section

namespace QromOT.BatchOT.Grouped.Shape

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held Lend Reply resource)
open QromOT.BatchOTq

variable {P : Params} (S : Shape P)

/-- An address encodes the session, purpose and complete typed input. All
answer encodings use one width, as required by the global XOR interface. -/
structure Encoding (Sid : Type) where
  address : BitCode (Sid × S.Address)
  width : ℕ
  answer : (x : S.Address) → S.Value x ↪ (Fin width → Bool)
  /-- An explicit decoder of answer words, defined on every word (also off the range of
  `answer`), so that a read is a fixed function of the measured register. -/
  decode : (x : S.Address) → (Fin width → Bool) → S.Value x
  decode_answer : ∀ x v, decode x (answer x v) = v

namespace Encoding

variable {S} {Sid : Type} (E : S.Encoding Sid)

abbrev setupL (_ : ℕ) := Lend (V := S.Value) E.address.width E.width
abbrev setupR (S : Shape P) := Reply S.Value

variable [DecidableEq Sid] [∀ x, Nonempty (S.Value x)]

/-- The same CSLib programmable resource is used on the two sides. -/
abbrev setup [Fintype Sid] : QGlobalSetup
    (fun k => Stamped (Position Sid 2) (E.setupL k))
    (Stamped (Position Sid 2) (setupR S)) :=
  fun _ => resource 2 E.answer E.address.dec

abbrev Scratch := Fin (E.address.width + E.width)
abbrev Ports (sid : Sid) :=
  QPorts (E.Scratch ⊕ Empty) (Inside (held sid 2) (E.setupL 0))
    (Inside (held sid 2) (setupR S))

/-- Each individual lookup is one public evaluation with the active
party's authenticated origin. The scratch register starts and ends at zero. -/
def read (sid : Sid) (i : Fin 2) (x : S.Address) : ProbOracleComp (E.Ports sid) (S.Value x) := do
  let w := E.address.width + E.width
  let a := Fin.append (E.address.enc (sid,x)) (0 : Fin E.width → Bool)
  let _ ← ProbOracleComp.query (spec := E.Ports sid)
    (.inl ⟨w,Function.Embedding.inl,.unitary (OracleLayout.xorConstGate a)⟩)
  let _ ← ProbOracleComp.query (spec := E.Ports sid)
    (.inr ⟨(⟨⟨sid,some i⟩,rfl⟩,.eval),Function.Embedding.inl⟩)
  let y ← ProbOracleComp.query (spec := E.Ports sid)
    (.inl ⟨w,Function.Embedding.inl,.measure⟩)
  let _ ← ProbOracleComp.query (spec := E.Ports sid)
    (.inl ⟨w,Function.Embedding.inl,.unitary (OracleLayout.xorConstGate y)⟩)
  return E.decode x (fun j => y (Fin.natAdd E.address.width j))

def active (q : S.Schedule) : Fin 2 :=
  match q with
  | .read i | .deliver i => i
  | .inject i _ => i + 1

variable [LocalCodec S.codec] [Nonempty S.codec.Random] [Nonempty P.OutSeed]
  [Nonempty {δ : P.L // P.π δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The network may delay either input, inspect or deliver a pending message,
or inject from a corrupted party. The protocol has no read access to a table
except by the public evaluation above. -/
def real (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) :
    QGlobalProtocol 2 (BatchInput P) (OTOutput P.Output) S.Schedule (Option S.Message)
      (fun k => Inside (held sid 2) (E.setupL k)) (Inside (held sid 2) (setupR S))
      (fun _ => E.Scratch) (fun _ => LP P) (fun _ _ => Empty) :=
  fun _ C => {
    State := S.Memory
    init := do
      let r ← S.receiverCoins keyS
      let s ← S.senderCoins encS
      return {r,s}
    handle
      | .inl (i,x) => fun st => pure (party C i x st)
      | .inr q => fun st => ProbOracleComp.simulate (E.read sid (active q)) (network C q st) }

def functionality (P : Params) :
    QIdealFunctionality 2 (BatchInput P) (OTOutput P.Output) OTBackdoor OTBackdoorReply
      (fun _ => LP P) (fun _ _ => Empty) where
  State := BatchState P
  init _ _ := pure {}
  onInput _ i x s := pure (inputStep i x s)
  onBackdoor _ q s := pure (backdoorStep q s)

/-- Only the reserved functionality position forwards programming requests. -/
abbrev ideal (sid : Sid) :=
  Quantum.ProgrammableRO.wrap E.address.width E.width sid S.Value (functionality P)

end Encoding
end QromOT.BatchOT.Grouped.Shape
