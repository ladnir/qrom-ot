import EchoOT.BatchOT.Global.ReceiverMixture
import EchoOT.BatchOT.Global.ReceiverWide
import EchoOT.BatchOT.Global.ReceiverRuntime
import EchoOT.BatchOT.Global.ReceiverSessionLaw

/-! # A single caller for the receiver hybrids with the global public port -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverPublicCaller
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Programmable GlobalLayout
open ReceiverRuntime (Schedule)
open EchoOT.BatchOTq.Receiver FS FS.ReceiverExchange

variable {P : Params} {Sid W Ref α : Type} [Session Sid] [ds : DecidableEq Sid]
  [Wires W] [Fintype Ref] [DecidableEq Ref]

abbrev Lends (P : Params) (Sid : Type) [Session Sid] :=
  Sum.elim (Sum.elim (LP P) (fun _ : Schedule P => Empty)) (PublicLend (addressBits P Sid) (answerBits P))

def toClassical : Schedule P → ReceiverFSContext.ClassicalQuery P
  | .deliver i => .deliver i
  | .read i => .read i
  | .inject i m => .inject i m

abbrev Input (P : Params) (Sid W : Type) [Session Sid] :=
  QPorts W (Lends P Sid)
    (execSpec 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P)) ⊕ₒ PublicSpec)

def relabelCall :
    (q : QOp W ⊕ (Σ i, Lends P Sid i ↪ W)) → ProbOracleComp
      (ReceiverWide.Source P W (addressBits P Sid) (answerBits P)) (Input P Sid W q)
  | .inl op => ProbOracleComp.query (spec := ReceiverWide.Source P W (addressBits P Sid) (answerBits P)) (.inl op)
  | .inr ⟨.inl (.inl p),e⟩ => ProbOracleComp.query (spec := ReceiverWide.Source P W (addressBits P Sid) (answerBits P)) (.inr ⟨.inl (.inl p),e⟩)
  | .inr ⟨.inl (.inr q),e⟩ => ProbOracleComp.query (spec := ReceiverWide.Source P W (addressBits P Sid) (answerBits P)) (.inr ⟨.inl (.inr (toClassical q)),e⟩)
  | .inr ⟨.inr .eval,e⟩ => ProbOracleComp.query (spec := ReceiverWide.Source P W (addressBits P Sid) (answerBits P)) (.inr ⟨.inr .eval,e⟩)

def relabel (Z : ProbOracleComp (Input P Sid W) α) :=
  ProbOracleComp.simulate (relabelCall (P := P) (Sid := Sid) (W := W)) Z

/-- Count the environment's coherent global queries on the unmodified public schedule. -/
def price : ((Fin 2 × BatchInput P) ⊕ Schedule P) ⊕ Public → ℕ
  | .inr .eval => 1
  | _ => 0

omit [ds : DecidableEq Sid] [Wires W] in
theorem relabel_cost (Z : ProbOracleComp (Input P Sid W) α) {Q : ℕ}
    (h : OracleComp.IsCostBounded (portCost price) Z Q) :
    OracleComp.IsCostBounded (portCost ReceiverFSContext.publicCost) (relabel Z) Q := by
  let c : QOp W ⊕ (Σ i, Lends P Sid i ↪ W) → ℕ := fun q => match q with
    | .inl _ => 0
    | .inr ⟨i,_⟩ => price i
  have hc : portCost (WZ := W) (LE := Lends P Sid) price = Sum.elim (fun _ => 0) c := by
    funext q
    rcases q with _ | _ | _ <;> rfl
  rw [hc] at h
  let d : QOp W ⊕ (Σ i, ReceiverFSContext.ExportsL P (addressBits P Sid) (answerBits P) i ↪ W) → ℕ :=
    fun q => match q with
    | .inl _ => 0
    | .inr ⟨i,_⟩ => ReceiverFSContext.publicCost i
  have hd : portCost (WZ := W) (LE := ReceiverFSContext.ExportsL P (addressBits P Sid) (answerBits P))
      ReceiverFSContext.publicCost = Sum.elim (fun _ => 0) d := by
    funext q
    rcases q with _ | _ | _ <;> rfl
  rw [hd]
  apply ProbOracleComp.isCostBounded_simulate (cost := c) _ h
  rintro (op | ⟨(p | q) | ⟨⟩,e⟩) <;> exact OracleComp.IsCostBounded.query _

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- The evaluator passed to the caller is sampled independently of the
target. The routing circuit suppresses its target-SID component. -/
def caller (sid : Sid) (bank : Sid → FixedTables.Tables P) (Z : ProbOracleComp (Input P Sid W) α) :=
  ReceiverWide.compile (layout P Sid) sid (answer (layout P Sid) {tables := bank}) (relabel Z)

/-- The checked four-round middle hybrids for the same physical wide caller
on both sides, after sampling the auxiliary bank. The single public budget
bounds each target port separately. The caller's initial state may be entangled. -/
theorem distance (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (hS : encS.eval = P.encLaw) (H : Rows.RowHiding P) {c : ℝ} (hc : 0 < c) (κ : ℕ)
    (Z : ProbOracleComp (Input P Sid W) α) (ρ : DeviceState (Wires.card W) Ref Unit)
    (E : Set α) {Q : ℕ} (hZ : OracleComp.IsCostBounded (portCost price) Z Q) :
    |(((independentTables P Sid).eval.bind fun b =>
        (FS.ReceiverExchange.real encS keyS κ).run (caller sid b Z) (ReceiverWide.prepare ρ)).toOuterMeasure E).toReal -
      (((independentTables P Sid).eval.bind fun b =>
        (((adapter (P := P)).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
          (Sim.Wid P (Glue.rowsPart P encS) κ)).run (caller sid b Z) (ReceiverWide.prepare ρ)).toOuterMeasure E).toReal| ≤
      Case.clippedReceiverBound H c Q Q := by
  apply ReceiverLocalChain.mixed encS keyS hS H hc
  · intro b
    exact ReceiverWide.compile_cost true _ _ _ _ (relabel_cost Z hZ)
  · intro b
    exact ReceiverWide.compile_cost false _ _ _ _ (relabel_cost Z hZ)

end EchoOT.BatchOT.Global.ReceiverPublicCaller
