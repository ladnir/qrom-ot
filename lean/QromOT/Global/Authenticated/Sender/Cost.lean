import QromOT.Global.Authenticated.Sender.Trace
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-! Pathwise programming-entry cost of the actual native corrupt-sender controller. -/
noncomputable section
namespace QromOT.BatchOT.Global.AuthSender

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CorruptSender
open ReceiverRuntime (Schedule W Reg)
open SenderRuntime (Memory Runtime RuntimeSpec)
open OracleComp (IsCostBounded)
open AuthenticatedForward (Access)
open SessionRouting (Word)

variable {P : Params} {Sid : Type} [Session Sid]

/-- Count every entry submitted to the wrapper by this controller. -/
def entries (s : Sid) : RoutedNetQ 2 (BatchInput P) (AuthenticatedForward.Back P) ⊕
    (↥(Access s {0}) × Quantum.ProgrammableRO.Request (AuthenticatedLayout.Value (P := P))) → ℕ
  | .inl (.inr (.inr w)) => w.length
  | _ => 0

private abbrev Call (P : Params) (Sid : Type) [Session Sid] :=
  QOp (W P Sid) ⊕ (Σ j, Sum.elim (SenderRuntime.NetworkL P)
    (Programmable.PublicLend (GlobalLayout.addressBits P Sid) (GlobalLayout.answerBits P)) j ↪ W P Sid)

private def callCost : Call P Sid → ℕ
  | .inr ⟨.inl (.inr (.inr (.sender ..))),_⟩ => 4 * Fintype.card P.Row
  | _ => 0

private abbrev cost : ℕ ⊕ Call P Sid → ℕ := Sum.elim (fun _ => 0) callCost

private theorem charge_query (q : Call P Sid) :
    IsCostBounded cost (ProbOracleComp.query (spec := RuntimeSpec P Sid) q) (callCost q) :=
  IsCostBounded.query (Sum.inr q)

private theorem read_cost (s : Sid) (h : HashPort) (x : Word (h.inputBits P)) :
    IsCostBounded cost (SenderRuntime.readNative s h x) 0 := by
  unfold SenderRuntime.readNative ReceiverBasisRead.readPublic ReceiverBasisRead.readWord
  apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
  refine (charge_query (.inl ⟨_,Function.Embedding.inl,.unitary _⟩)).bind
    (n := 0) (m := 0) fun _ => ?_
  refine (charge_query (.inr ⟨.inr .eval,Function.Embedding.inl⟩)).bind
    (n := 0) (m := 0) fun _ => ?_
  refine (charge_query (.inl ⟨_,Function.Embedding.inl,.measure⟩)).bind
    (n := 0) (m := 0) fun measured => ?_
  exact (charge_query (.inl ⟨_,Function.Embedding.inl,.unitary _⟩)).bind
    (n := 0) (m := 0) fun _ => .pure _ 0

private theorem ideal_cost (q : Receiver.Sim.FQ P) :
    IsCostBounded cost (SenderRuntime.callIdeal (Sid := Sid) q) 0 := by
  rcases q with ⟨i,x⟩ | x
  · cases x <;> unfold SenderRuntime.callIdeal SenderRuntime.callNet <;>
      exact (charge_query _).bind (n := 0) (m := 0) fun _ => .pure _ 0
  · unfold SenderRuntime.callIdeal SenderRuntime.callNet
    exact (charge_query _).bind (n := 0) (m := 0) fun _ => .pure _ 0

private theorem install_cost (f : P.Flight1) (z : P.Row → ZMod 2 → P.Pad)
    (K : P.Row → ZMod 2 → P.Key) :
    IsCostBounded cost (SenderRuntime.install (Sid := Sid) (.sender f z K))
      (4 * Fintype.card P.Row) := by
  unfold SenderRuntime.install SenderRuntime.callNet
  exact (charge_query _).bind (n := 4 * Fintype.card P.Row) (m := 0) fun _ => .pure _ 0

variable [Nonempty P.Table] [Nonempty P.Seed]

open RoutedOracle in
private theorem interpret_cost (s : Sid)
    (q : QOp Empty ⊕ (Σ j, FS.KeyMemory.FourL P j ↪ Empty)) :
    IsCostBounded cost (SenderRuntime.interpret s q) 0 := by
  rcases q with op | ⟨((q | q) | (q | q)),e⟩
  · exact charge_query _
  · cases q with
    | read x => exact (read_cost s .main _).bind (m := 0) fun _ => .pure _ 0
    | query => exact .pure _ 0
  · cases q with
    | read x => exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (read_cost s .bind _)
    | query => exact .pure _ 0
  · cases q with
    | read x => exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (read_cost s .first _)
    | query => exact .pure _ 0
  · cases q with
    | read x => exact (read_cost s .challenge _).bind (m := 0) fun _ => .pure _ 0
    | query => exact .pure _ 0

private theorem simulate_no_write {α : Type} (s : Sid)
    (p : ProbOracleComp (FS.KeyMemory.FourPorts P Empty) α) :
    IsCostBounded cost (ProbOracleComp.simulate (SenderRuntime.interpret s) p) 0 := by
  apply ProbOracleComp.isCostBounded_simulate (cost := fun _ => 0) (cost' := callCost)
  · exact interpret_cost s
  · exact IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) p

private theorem first_cost (s : Sid) (m : Memory P) :
    IsCostBounded cost (SenderRuntime.first s m) (4 * Fintype.card P.Row) := by
  unfold SenderRuntime.first SenderRuntime.setupKeys
  refine (simulate_no_write s _).bind_zero_left fun K => ?_
  refine (install_cost (Sid := Sid) _ _ K).bind_zero_right fun ok => ?_
  split
  · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (read_cost s .first _)).bind
      (m := 0) fun _ => .pure _ 0
  · exact .pure _ 0

variable [Nonempty P.OutSeed]
private theorem recv_cost (s : Sid) (cfg : SimConfig P) (m : Memory P) (msg : FS.Message P) :
    IsCostBounded cost (SenderRuntime.recv s cfg m msg) 0 := by
  cases hp : m.phase <;> cases msg <;> simp only [SenderRuntime.recv,hp] <;> try exact .pure _ 0
  · refine (ideal_cost (Sid := Sid) (P := P) (.inr .query)).bind (m := 0) fun status => ?_
    split
    · refine (simulate_no_write s _).bind (m := 0) fun r => ?_
      rcases r with _ | ⟨_,_⟩
      · exact (ideal_cost (Sid := Sid) (P := P) (.inr .abort)).bind (m := 0) fun _ => .pure _ 0
      · exact .pure _ 0
    · exact .pure _ 0
  · refine (simulate_no_write s _).bind (m := 0) fun pairs => ?_
    exact (ideal_cost (Sid := Sid) (.inl (0,.send pairs))).bind (m := 0) fun _ =>
      (ideal_cost (Sid := Sid) (P := P) (.inr .deliver)).bind (m := 0) fun _ => .pure _ 0

private theorem step_cost (s : Sid) (cfg : SimConfig P) (m : Memory P) (q : Schedule P) :
    IsCostBounded cost (SenderRuntime.step s cfg q m) (requests m q * (4 * Fintype.card P.Row)) := by
  cases q with
  | read => exact .pure _ _
  | inject i msg =>
    by_cases hi : i = 0
    · exact (by simpa only [SenderRuntime.step,hi,ite_true] using
        recv_cost s cfg {m with fromSender := some msg} msg : IsCostBounded cost _ 0).mono (Nat.zero_le _)
    · simp only [SenderRuntime.step,hi,ite_false]
      exact .pure _ _
  | deliver i =>
    by_cases hi : i = 1
    · cases hp : m.phase <;> cases hm : m.fromSender <;>
        simp only [SenderRuntime.step,requests,SenderRuntimeHybrid.trigger,SenderSchedule.before,
          hi,hp,hm,ite_true,ite_false,decide_true,Bool.true_and,Bool.false_and,Bool.false_eq_true,
          Nat.one_mul,Nat.zero_mul] <;>
        first | exact first_cost s m | exact recv_cost s cfg m _ | exact .pure _ _
    · simp only [SenderRuntime.step,hi,ite_false]
      exact .pure _ _

/-- The actual redirected step cannot submit a programming entry except on
the first receiver delivery. That activation carries all four entries per row. -/
theorem redirected_cost (s : Sid) (cfg : SimConfig P) (m : Memory P) (q : Schedule P) :
    IsCostBounded (portCost (entries (P := P) s))
      (ProbOracleComp.simulate (redirect s {0}) (SenderRuntime.step s cfg q m))
      (requests m q * (4 * Fintype.card P.Row)) := by
  let charge : (QOp (W P Sid) ⊕ (Σ j, Sum.elim (AuthenticatedForward.NetworkL P)
    (GlobalPort.Inside (Access s {0}) (AuthenticatedForward.LocalL P Sid)) j ↪ W P Sid)) → ℕ
    | .inl _ => 0
    | .inr ⟨j,_⟩ => entries s j
  have h : IsCostBounded (Sum.elim (fun _ : ℕ => 0) charge)
      (ProbOracleComp.simulate (redirect s {0}) (SenderRuntime.step s cfg q m))
      (requests m q * (4 * Fintype.card P.Row)) := by
    apply ProbOracleComp.isCostBounded_simulate (cost := callCost) (cost' := charge)
    · rintro (op | ⟨(p | b | w) | ⟨⟩,e⟩)
      · exact IsCostBounded.query (Sum.inr _)
      · exact IsCostBounded.query (Sum.inr _)
      · exact IsCostBounded.query (Sum.inr _)
      · cases w with
        | sender f z K =>
          simp only [redirect, OTEndpoint.principal, Programmable.Batch.role, ite_true, batch, callCost]
          rw [← write_length f z K]
          exact IsCostBounded.query (Sum.inr _)
        | receiver x v =>
          simp only [redirect, OTEndpoint.principal, Programmable.Batch.role, callCost]
          have hn : ({0} : Finset (Fin 2)) ≠ {1} := by decide
          simp only [hn, ite_false]
          exact .pure _ 0
      · exact IsCostBounded.query (Sum.inr _)
    · exact step_cost s cfg m q
  refine h.of_le ?_
  rintro (_ | _ | ⟨_,_⟩) <;> exact le_rfl

end QromOT.BatchOT.Global.AuthSender
