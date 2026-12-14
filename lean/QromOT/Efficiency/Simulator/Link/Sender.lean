import QromOT.Efficiency.Simulator.Link.Receiver
import QromOT.Global.Authenticated.Sender.Cost

/-! # Cost of the sender's physical simulator activations -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedSimSender

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact CorruptSender SessionRouting
open CertifiedSimReceiver (readPublic_bound simulate_bound)
open SenderRuntime (Memory Runtime RuntimeSpec)
open ReceiverRuntime (Schedule W Reg)
open OracleComp (IsCostBounded IsQueryBounded)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem read_bound (sid : Sid) (g : HashPort) (x : Word (g.inputBits P)) :
    IsQueryBounded (SenderRuntime.readNative sid g x) 4 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (readPublic_bound _ _)

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem net_bound (j : RoutedNetQ 2 (BatchInput P) (OTEndpoint.Back P)) :
    IsQueryBounded (SenderRuntime.callNet (Sid := Sid) j) 1 := by
  rcases j with ⟨i,p⟩ | b
  · cases p <;> exact .query _
  · exact .query _

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem ideal_bound (j : Receiver.Sim.FQ P) :
    IsQueryBounded (SenderRuntime.callIdeal (Sid := Sid) j) 1 :=
  (net_bound (j.map id Sum.inl)).bind (m := 0) (fun _ => .pure _ 0)

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] in
theorem install_bound (j : Programmable.Batch P) :
    IsQueryBounded (SenderRuntime.install (Sid := Sid) j) 1 :=
  (net_bound (.inr (.inr j))).bind (m := 0) (fun _ => .pure _ 0)

open RoutedOracle in
omit [DecidableEq Sid] [Nonempty P.OutSeed] in
theorem interpret_bound (sid : Sid) (q : QOp Empty ⊕ (Σ j, FS.KeyMemory.FourL P j ↪ Empty)) :
    IsQueryBounded (SenderRuntime.interpret sid q) 4 := by
  rcases q with op | ⟨((q | q) | (q | q)),e⟩
  · exact (IsCostBounded.query _).mono (by decide)
  · cases q with
    | query => exact .pure _ _
    | read x => exact (read_bound sid .main _).bind (m := 0) (fun _ => .pure _ 0)
  · cases q with
    | query => exact .pure _ _
    | read x => exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (read_bound sid .bind _)
  · cases q with
    | query => exact .pure _ _
    | read x => exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (read_bound sid .first _)
  · cases q with
    | query => exact .pure _ _
    | read x => exact (read_bound sid .challenge _).bind (m := 0) (fun _ => .pure _ 0)

omit [DecidableEq Sid] [Nonempty P.OutSeed] in
theorem setupKeys_bound (sid : Sid) (k : P.Row × ZMod 2 → P.KeyCoins) :
    IsQueryBounded (SenderRuntime.setupKeys sid k) ((2 * Fintype.card P.Row) * 4) := by
  unfold SenderRuntime.setupKeys
  apply simulate_bound (interpret_bound sid) _ (by decide)
  apply FS.KeyMemory.core_bound
  have h : (SimSender.firstSetup (P := P)).card ≤ Fintype.card P.Row :=
    Finset.card_image_le.trans (by simp)
  exact (readEval_isBounded _ _ _ _ 0 (fun _ => by simp)).mono (by omega)

abbrev firstBudget (P : Params) : ℕ := (2 * Fintype.card P.Row) * 4 + 5
abbrev responseBudget (P : Params) : ℕ :=
  (5 + 2 * (3 + (Fintype.card P.Row + 1) * Fintype.card P.Check)) * 4 + 2
abbrev payloadBudget (P : Params) : ℕ := (2 * (2 * P.n)) * 4 + 2
abbrev activationBudget (P : Params) : ℕ := max (firstBudget P) (max (responseBudget P) (payloadBudget P))

omit [DecidableEq Sid] [Nonempty P.OutSeed] in
theorem first_bound (sid : Sid) (m : Memory P) :
    IsQueryBounded (SenderRuntime.first sid m) (firstBudget P) := by
  unfold SenderRuntime.first
  refine (setupKeys_bound sid m.k).bind (m := 5) fun K => ?_
  refine (install_bound (.sender _ _ K)).bind (m := 4) fun ok => ?_
  split
  · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr (read_bound sid .first _)).bind
      (m := 0) fun _ => .pure _ 0
  · exact .pure _ _

omit [DecidableEq Sid] in
theorem recv_bound (sid : Sid) (cfg : SimConfig P) (m : Memory P) (msg : FS.Message P) :
    IsQueryBounded (SenderRuntime.recv sid cfg m msg) (max (responseBudget P) (payloadBudget P)) := by
  cases hp : m.phase <;> cases msg <;> simp only [SenderRuntime.recv,hp] <;> try exact .pure _ _
  · apply IsCostBounded.mono _ (Nat.le_max_left _ _)
    refine IsCostBounded.mono (n := 1 + ((5 + 2 * (3 + (Fintype.card P.Row + 1) * Fintype.card P.Check)) * 4 + 1)) ?_ (by unfold responseBudget; omega)
    refine (ideal_bound (.inr .query)).bind
      (m := (5 + 2 * (3 + (Fintype.card P.Row + 1) * Fintype.card P.Check)) * 4 + 1) fun status => ?_
    split
    · refine (simulate_bound (interpret_bound sid) (FS.SenderReads.drawQ_bound _ _ _ _ _) (by decide)).bind
        (m := 1) fun r => ?_
      rcases r with _ | ⟨ab,f⟩
      · exact (ideal_bound (.inr .abort)).bind (m := 0) fun _ => .pure _ 0
      · exact .pure _ _
    · exact .pure _ _
  · apply IsCostBounded.mono _ (Nat.le_max_right _ _)
    refine (simulate_bound (interpret_bound sid) (FS.SenderReads.payloadQ_bound _ _ _) (by decide)).bind
      (m := 2) fun pairs => ?_
    exact (ideal_bound (.inl (0,.send pairs))).bind (m := 1) fun _ =>
      (ideal_bound (.inr .deliver)).bind (m := 0) fun _ => .pure _ 0

omit [DecidableEq Sid] in
theorem step_bound (sid : Sid) (cfg : SimConfig P) (m : Memory P) (q : Schedule P) :
    IsQueryBounded (SenderRuntime.step sid cfg q m) (activationBudget P) := by
  cases q with
  | read => exact .pure _ _
  | inject i msg =>
    by_cases hi : i = 0
    · exact (by simpa only [SenderRuntime.step,hi,ite_true] using
        recv_bound sid cfg {m with fromSender := some msg} msg : IsQueryBounded _ _).mono
          (Nat.le_max_right _ _)
    · simp only [SenderRuntime.step,hi,ite_false]
      exact .pure _ _
  | deliver i =>
    by_cases hi : i = 1
    · cases hp : m.phase <;> cases hm : m.fromSender <;>
        simp only [SenderRuntime.step, hi, hp, hm, ite_true] <;>
        first | exact (first_bound sid m).mono (Nat.le_max_left _ _) |
          exact (recv_bound sid cfg m _).mono (Nat.le_max_right _ _) | exact .pure _ _
    · simp only [SenderRuntime.step,hi,ite_false]
      exact .pure _ _

end QromOT.BatchOT.Global.CertifiedSimSender
