import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import QromOT.Grouped.PadGlobal
import QromOT.Global.Receiver.BasisRead

/-! # Resolving each native read against the current global oracle -/

noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Encoding

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State held)
open QromOT.BatchOT.Global

variable {P : Params} {S : Shape P} {Sid : Type}
  (E : S.Encoding Sid) (sid : Sid) (st : State Sid S.Value)

/-- Finite encodings suffice for the information-theoretic statements.
No efficiency claim for this enumeration (or its decoder) is required. -/
def finite (S : Shape P) (Sid : Type) [Fintype Sid] [∀ x, Nonempty (S.Value x)] :
    S.Encoding Sid where
  address := BitCode.rank _
  width := (BitCode.rank (Σ x, S.Value x)).width
  answer x := (⟨fun v => ⟨x,v⟩, by intro v w e; simpa using e⟩ :
    S.Value x ↪ Σ x, S.Value x).trans (BitCode.rank _).enc
  decode x := Function.invFun ((⟨fun v => ⟨x,v⟩, by intro v w e; simpa using e⟩ :
    S.Value x ↪ Σ x, S.Value x).trans (BitCode.rank _).enc)
  decode_answer x := Function.leftInverse_invFun (Function.Embedding.injective _)

abbrev Width := E.address.width + E.width

def placeScratch (m : ℕ) : E.Scratch ⊕ Empty ↪ Fin (m + E.Width) :=
  (Equiv.sumEmpty _ _).toEmbedding.trans (Fin.natAddEmb m)

/-- Resolution on the honest read path. Only public evaluations occur on
this path. The definition does not interpret the simulator's write port. -/
def resolve (m : ℕ) :
    (q : QOp (E.Scratch ⊕ Empty) ⊕
      (Σ g, Inside (held sid 2) (E.setupL 0) g ↪ E.Scratch ⊕ Empty)) →
      ProbOracleComp (WriteExecution.ClosedPorts (Fin (m + E.Width))) (E.Ports sid q)
  | .inl op => ProbOracleComp.query (spec := WriteExecution.ClosedPorts _)
      (.inl (op.map (E.placeScratch m)))
  | .inr ⟨(_, .eval),e⟩ => WriteExecution.evalOn (e.trans (E.placeScratch m))
      (xorGate (st.answer E.answer E.address.dec))
  | .inr ⟨(_, .program _),_⟩ => pure false

variable [∀ x, Nonempty (S.Value x)] {m : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]

theorem resolve_read (i : Fin 2) (x : S.Address) :
    ProbOracleComp.simulate (E.resolve sid st m) (E.read sid i x) =
      E.decode x <$>
      ReceiverBasisRead.closedRead (Fin.natAddEmb m) (E.address.enc (sid,x))
        (st.answer E.answer E.address.dec) := by
  simp only [read, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
    ProbOracleComp.simulate_query, resolve]
  rfl

theorem read_joint (i : Fin 2) (x : S.Address) (ρ : DeviceState m Ref Unit) :
    ProbOracleComp.runWith (closedHandler (Fin (m + E.Width)))
      (ProbOracleComp.simulate (E.resolve sid st m) (E.read sid i x))
      (zeroExtend ρ E.Width) = PMF.pure (localTable sid st x,zeroExtend ρ E.Width) := by
  rw [resolve_read, ProbOracleComp.runWith_map, ReceiverBasisRead.run_closedRead, PMF.pure_map]
  rw [State.answer_some E.answer st (E.address.dec_enc (sid,x))]
  exact congrArg PMF.pure (Prod.ext (E.decode_answer x _) rfl)

/-- Resolve a complete adaptive sequence of typed reads in one activation.
The entire spectator and the private scratch are returned unchanged. -/
theorem reads_joint {α : Type} (i : Fin 2) (p : S.Code α) (x : α)
    (h : Reads.Returns (localTable sid st) p x) (ρ : DeviceState m Ref Unit) :
    ProbOracleComp.runWith (closedHandler (Fin (m + E.Width)))
      (ProbOracleComp.simulate (E.resolve sid st m)
        (ProbOracleComp.simulate (E.read sid i) p)) (zeroExtend ρ E.Width) =
          PMF.pure (x,zeroExtend ρ E.Width) := by
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.runWith_simulate]
  let ψ := zeroExtend ρ E.Width
  have hs := ProbOracleComp.runWith_map_state_of_invariant Reads.lookup
    (fun q => ProbOracleComp.runWith (closedHandler (Fin (m + E.Width)))
      (ProbOracleComp.simulate (E.resolve sid st m) (E.read sid i q)))
    (fun _ => ψ) (fun t => t = localTable sid st)
    (by rintro q t rfl y u hu; simp [Reads.lookup] at hu; exact hu.2)
    (by rintro q t rfl; rw [read_joint]; simp [Reads.lookup, ψ]) p _ rfl
  unfold Reads.Returns at h
  rw [h, PMF.pure_map] at hs
  exact hs.symm

end QromOT.BatchOT.Grouped.Shape.Encoding
