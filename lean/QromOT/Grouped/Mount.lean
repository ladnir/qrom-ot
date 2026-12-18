import QromOT.Grouped.Activation
import QromOT.Grouped.Simulator
import CslibFrontier.Crypto.Protocols.UC.Quantum.Worlds

/-! # Routing actual scheduled reads through the authenticated resource -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State held)
open QromOT.BatchOT.Global QromOT.BatchOT.Global.AuthenticatedAbsorb
open ReceiverBasisRead
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 1000000

variable {P : Params} {S : Shape P} {Sid : Type} {W Ref α : Type}
  (E : S.Encoding Sid) (sid : Sid) (g : State Sid S.Value)
  [∀ x, Nonempty (S.Value x)]

abbrev RealW := E.Scratch ⊕ Empty

def load (W : Type) (x : S.Address) : ProbOracleComp
    (WriteExecution.ClosedPorts (W ⊕ E.RealW)) (S.Value x) :=
  Function.invFun (E.answer x) <$>
    closedRead (Function.Embedding.inl.trans Function.Embedding.inr)
      (E.address.enc (sid,x)) (g.answer E.answer E.address.dec)

theorem load_run [Wires W] [Fintype Ref] [DecidableEq Ref]
    (x : S.Address) (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler (W ⊕ E.RealW)) (E.load sid g W x)
      (zeroExtend ρ E.Width) = PMF.pure (localTable sid g x,zeroExtend ρ E.Width) := by
  have hidx : ((Function.Embedding.inl.trans Function.Embedding.inr : E.Scratch ↪ W ⊕ E.RealW)
      |>.trans Wires.equiv.toEmbedding) = Fin.natAddEmb (Wires.card W) := by ext i; rfl
  unfold load
  rw [ProbOracleComp.runWith_map]
  simp only [closedRead,readWord,WriteExecution.evalOn,
    ProbOracleComp.runWith_bind]
  erw [ProbOracleComp.runWith_query,closedHandler_unitary,PMF.pure_bind,hidx,appendBasis_load]
  erw [ProbOracleComp.runWith_query,closedHandler_unitary,PMF.pure_bind,hidx,appendBasis_xor]
  erw [ProbOracleComp.runWith_query,closedHandler_measure,hidx,appendBasis_measure,PMF.pure_bind]
  erw [ProbOracleComp.runWith_query,closedHandler_unitary,PMF.pure_bind,hidx,appendBasis_clear,
    ProbOracleComp.runWith_pure]
  simp [SessionRouting.xorMap]
  rw [State.answer_some E.answer g (E.address.dec_enc (sid,x))]
  exact congrArg PMF.pure (Prod.ext (Function.leftInverse_invFun (E.answer x).injective _) rfl)

variable [Fintype Sid] [DecidableEq Sid] (k : ℕ) (e : Empty ↪ W)

abbrev below := (E.setup k).below E.Scratch (Quantum.resolve e)

def mounted (i : Fin 2) (x : S.Address) :=
  ProbOracleComp.simulate (Quantum.GlobalPort.component (B := setupR S)
    (L := E.setupL k) (held sid 2)) (E.read sid i x)

theorem mount_action (i : Fin 2) (x : S.Address) :
    (E.below k e).runFrom (E.mounted sid k i x) g =
      (fun a => (a,g)) <$> E.load sid g W x := by rfl

theorem mount_code (i : Fin 2) (Y : S.Code α) :
    (E.below k e).runFrom (ProbOracleComp.simulate (E.mounted sid k i) Y) g =
    (fun a => (a,g)) <$> ProbOracleComp.simulate (E.load sid g W) Y := by
  induction Y using ProbOracleComp.induction generalizing g with
  | pure _ => rfl
  | sample_bind n next ih =>
    rw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample,ProbOracleComp.simulate_sample]
    erw [Machine.runFrom_bind,Machine.runFrom_sample,bind_map_left,map_bind]
    apply bind_congr
    intro a
    exact ih a g
  | query_bind j next ih =>
    rw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query,ProbOracleComp.simulate_query]
    erw [Machine.runFrom_bind,mount_action,bind_map_left,map_bind]
    apply bind_congr
    intro a
    exact ih a g

end QromOT.BatchOT.Grouped.Shape.Encoding
