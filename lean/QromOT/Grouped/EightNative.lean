module

public import QromOT.Grouped.EightBudget
public import QromOT.Protocol.Interactive.Machine
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ProgrammingWrapper
public import CslibFrontier.Crypto.Protocols.UC.Quantum.OracleLayout

/-! # Single-head OT as a native authenticated global protocol -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Eight
open Cslib Protocol QromOT.BatchOT.Grouped.Eight.Ring
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 900000

namespace Suite
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside Stamped)
open Cslib.Crypto.Protocols.UC.ProgrammableRO (Position)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held Lend Reply resource)


variable (S : Suite)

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
abbrev setupR (S : Suite) := Reply S.Value

variable [DecidableEq Sid]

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

abbrev Width := E.address.width + E.width

def initial (enc : ProbComp Coins) (key : ProbComp S.SK) : ProbComp S.Memory := do
  let secret ← QromOT.BatchOTq.samplePi (ι := S.G) key
  let choice ← ProbComp.uniform (S.G → Digit)
  let z ← ProbComp.uniform (S.G → Pad)
  let l ← ProbComp.uniform (S.G → Pad)
  let b ← ProbComp.uniform (Bits S.n)
  let r : S.TapeR := ⟨secret,choice,z,l,b⟩
  let ξ ← ProbComp.uniform Nonce
  let η ← ProbComp.uniform Salt
  let c ← QromOT.BatchOTq.samplePi (ι := S.G) enc
  have : Nonempty {d : Seed // S.π d = 1} := ⟨S.one,S.odd⟩
  let d ← ProbComp.uniform {d : Seed // S.π d = 1}
  let ζ ← ProbComp.uniform Salt
  return {r,s := ⟨ξ,η,c,d.val,ζ⟩}

abbrev LP (S : Suite) : Fin 2 × S.Request → Type := fun _ => Empty

def real (sid : Sid) (enc : ProbComp Coins) (key : ProbComp S.SK) :
    QGlobalProtocol 2 S.Request S.Result S.Schedule (Option S.Message)
      (fun k => Inside (held sid 2) (E.setupL k)) (Inside (held sid 2) (setupR S))
      (fun _ => E.Scratch) (fun _ => LP S) (fun _ _ => Empty) :=
  fun _ C => {
    State := S.Memory
    init := initial enc key
    handle
      | .inl (i,x) => fun st => pure (party C i x st)
      | .inr q => fun st => ProbOracleComp.simulate (E.read sid (active q)) (network C q st).code }

structure IdealState (S : Suite) where
  pairs : Option S.InputPairs := none
  choice : Option (Bits S.n) := none
  delivered : Bool := false
  aborted : Bool := false

def output (st : IdealState S) : Option S.Result :=
  if st.aborted then some .aborted else
  if st.delivered then do
    let M ← st.pairs
    let σ ← st.choice
    return .delivered (fun j => M j (σ j))
  else none

def inputStep (i : Fin 2) (x : S.Request) (st : IdealState S) :
    Option S.Result × IdealState S :=
  match x with
  | .send M => if i = 0 ∧ st.pairs.isNone then (none,{st with pairs := some M}) else (none,st)
  | .choose σ => if i = 1 ∧ st.choice.isNone then (none,{st with choice := some σ}) else (none,st)
  | .query => (if i = 1 then output st else none,st)

def backdoorStep (q : OTBackdoor) (st : IdealState S) : OTBackdoorReply × IdealState S :=
  match q with
  | .query => (.status ⟨st.pairs.isSome,st.choice.isSome,st.delivered,st.aborted⟩,st)
  | .deliver => if st.pairs.isSome && st.choice.isSome && !st.aborted then
      (.ack,{st with delivered := true}) else (.ack,st)
  | .abort => if !st.delivered then (.ack,{st with aborted := true}) else (.ack,st)

def functionality (S : Suite) :
    QIdealFunctionality 2 S.Request S.Result OTBackdoor OTBackdoorReply
      (fun _ => LP S) (fun _ _ => Empty) where
  State := IdealState S
  init _ _ := pure {}
  onInput _ i x s := pure (inputStep i x s)
  onBackdoor _ q s := pure (backdoorStep q s)

abbrev ideal (sid : Sid) :=
  Quantum.ProgrammableRO.wrap E.address.width E.width sid S.Value (functionality S)

end Encoding

end Suite
end QromOT.BatchOT.Grouped.Eight
