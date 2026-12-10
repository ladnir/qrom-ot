module

public import EchoOT.HonestSimulationRoleQuiet
public import EchoOT.NativeImplementationSimulator
public import EchoOT.NativeImplementationRole

/-!
# Compile the empty-corruption word program through the native wrapper

The provider supplies encoded word routines and their local correctness
laws. The wire layout then invokes the existing reversible compiler and
native actor batch. The same static role selector can combine the honest
routine with the two corruption routines.
-/

public section

namespace EchoOT.HonestSimulation.Role

open LocalUC NativeImplementation NativeImplementation.Receiver
open Cslib.Quantum Turing.MultiTapeTM

variable {O : Oracle} {n : ℕ} (I : Instance O) (A : Controller O)

@[expose] def Pending.actorInput {pub : I.Public n} : Pending I pub → Option Word
  | .wrap w => some w
  | _ => none

@[expose] def Pending.oracleAddress {pub : I.Public n} : Pending I pub → Option (O.Address n)
  | .load _ _ a => some a
  | _ => none

/-- The word implementation must match the actual typed role. Separate
input/output embeddings specify the register allocation and the public
setup and private tape representations on each supported input. -/
structure WordPrograms (answers : ResponseCodec O) where
  before : WordRoutine
  after : WordRoutine
  beforeInput : ∀ n (pub : I.Public n), Tape I pub → Memory I pub → Word → Mail → Word
  beforeOutput : ∀ n (pub : I.Public n), Pending I pub → Word
  afterInput : ∀ n (pub : I.Public n), Memory I pub → Pending I pub → Word → Word → Word
  afterOutput : ∀ n (pub : I.Public n), SideAction × Memory I pub → Word
  before_exact : ∀ s (a : I.Public s.securityParameter) t mem w m,
    before.run (s,beforeInput s.securityParameter a t mem w m) =
      beforeOutput s.securityParameter a (prepare I A a answers t mem w m)
  after_exact : ∀ s (a : I.Public s.securityParameter) mem pending w r,
    after.run (s, afterInput s.securityParameter a mem pending w r) =
      afterOutput s.securityParameter a (finish I a mem pending w r)

namespace WordPrograms

variable {answers : ResponseCodec O} (P : WordPrograms I A answers)
variable {cap : ℕ → ℕ}

abbrev Layout :=
  SimulatorLayout A cap P.before P.after P.before.compile P.after.compile

/-- The honest arm is a genuine native controller built from the same
shared compiler as the two corrupted arms. -/
noncomputable abbrev controller (L : P.Layout (cap := cap))
    (capTime : ComputableInPolyTime cap encUnary encUnary)
    (bounds : ∀ n i, i < candidateCount A n →
      (A.circuit.description n i).width + (A.circuit.description n i).instructions.length ≤ cap n)
    (receive ticks : Budget) : Controller O :=
  L.controller capTime bounds receive ticks

end WordPrograms

/-- The role dispatcher leaves the honest program's result alone on the
actual empty-corruption header. The virtual adversary's external mailbox
may still have an arbitrarily long truncated suffix. -/
theorem empty_role_selected (S : Controller O) (pub : I.Public n) (m : Mail)
    (cap : 4 ≤ S.receive.eval n) (honest sender receiver : Word → Word) :
    let input := S.read n (frame (I.publicWord n ∅ pub) m)
    chooseRole id honest sender receiver input = honest input := by
  dsimp only
  unfold chooseRole
  rw [id_eq, receivedRoles_native I S n ∅ pub m cap]
  rfl

end EchoOT.HonestSimulation.Role
