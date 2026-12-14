import QromOT.Global.Authenticated.ForwardCost
import QromOT.Security.OracleSimulation.ReceiverBudget

/-! # Cost of the receiver's physical simulator activations -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedSimReceiver

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Compact SessionRouting ReceiverRuntime ReceiverRuntimeCosts
open OracleComp (IsCostBounded IsQueryBounded)
open Programmable (Public PublicSpec PublicLend)

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]

theorem readPublic_bound {J W : Type} {L R : J → Type} {a b : ℕ}
    (e : Fin (a+b) ↪ W) (x : Word a) :
    IsQueryBounded (ReceiverBasisRead.readPublic (OtherL := L) (OtherSpec := R) (b := b) e x) 4 := by
  unfold ReceiverBasisRead.readPublic ReceiverBasisRead.readWord
  refine IsCostBounded.bind (n := 1) (m := 3) ?_ ?_
  · exact .query _
  intro _
  refine IsCostBounded.bind (n := 1) (m := 2) ?_ ?_
  · exact .query _
  intro _
  refine IsCostBounded.bind (n := 1) (m := 1) ?_ ?_
  · exact .query _
  intro _
  refine IsCostBounded.bind (n := 1) (m := 0) ?_ ?_
  · exact .query _
  · exact fun _ => .pure _ 0

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] in
theorem readNative_bound (sid : Sid) (g : HashPort) (x : Word (g.inputBits P)) :
    IsQueryBounded (ReceiverRuntime.readNative sid g x) 4 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (readPublic_bound _ _)

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] in
theorem receiverNet_bound (j : RoutedNetQ 2 (BatchInput P) (ReceiverWrite.Back P)) :
    IsQueryBounded (ReceiverRuntime.callNet (Sid := Sid) j) 1 := by
  rcases j with ⟨i,p⟩ | b
  · cases p <;> exact .query _
  · exact .query _

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] in
theorem receiverIdeal_bound (j : Receiver.Sim.FQ P) :
    IsQueryBounded (ReceiverRuntime.callIdeal (Sid := Sid) j) 1 :=
  (receiverNet_bound (j.map id Sum.inl)).bind (m := 0) (fun _ => .pure _ 0)

omit [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] in
theorem receiverInstall_bound (j : ReceiverWrite.RequestWrite P) :
    IsQueryBounded (ReceiverRuntime.install (Sid := Sid) j) 1 :=
  (receiverNet_bound (.inr (.inr j))).bind (m := 0) (fun _ => .pure _ 0)

open RoutedOracle in
omit [DecidableEq Sid] [Nonempty P.Seed] [Nonempty P.Offset] in
theorem coreInterpret_bound (sid : Sid) (q : QOp Empty ⊕ (Σ g, ReceiverCore.Lend P g ↪ Empty)) :
    IsQueryBounded (ReceiverRuntime.coreInterpret sid q) 4 := by
  rcases q with op | ⟨j | ((_ | x) | (_ | x)),e⟩
  · exact (IsCostBounded.query _).mono (by decide)
  · exact (receiverIdeal_bound j).mono (by decide)
  · exact .pure _ _
  · exact (readNative_bound sid .main _).bind (m := 0) (fun _ => .pure _ 0)
  · exact .pure _ _
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (readNative_bound sid .bind _)

/-- Replacing each external operation by at most k instructions charges the
same factor to private samples as a conservative bound. -/
theorem simulate_bound {J K α : Type} {I : J → Type} {R : K → Type}
    {f : ∀ q, ProbOracleComp R (I q)} {Y : ProbOracleComp I α} {n k : ℕ}
    (hf : ∀ q, IsQueryBounded (f q) k) (hY : IsQueryBounded Y n) (hk : 1 ≤ k) :
    IsQueryBounded (ProbOracleComp.simulate f Y) (n*k) := by
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  have hp := hY.isCostBounded_mul_of_forall_le (cost := fun _ => k) (c := k) (fun _ => le_rfl)
  refine hp.interpret fun q => ?_
  cases q with
  | inl u =>
    change IsQueryBounded (ProbOracleComp.sample (ProbComp.unifFin u)) k
    exact (IsCostBounded.mono (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query u)) hk)
  | inr q => exact hf q
abbrev coreBudget (P : Params) : ℕ :=
  max (5 * Fintype.card P.Row + Fintype.card P.Check + 4) (4 + P.n)

abbrev activationBudget (P : Params) : ℕ := coreBudget P * 4 + (8 + (coreBudget P * 4 + 1))

omit [DecidableEq Sid] [Nonempty P.Seed] in
theorem send_bound (sid : Sid) (encS : ProbComp P.EncCoins) (mem : ReceiverCore.Memory P)
    (f : Flight P) :
    IsQueryBounded (ProbOracleComp.simulate (ReceiverRuntime.coreInterpret sid)
      (ReceiverCore.send encS mem f)) (coreBudget P * 4) :=
  simulate_bound (coreInterpret_bound sid) (ReceiverCore.send_isBounded encS mem f) (by decide)

omit [DecidableEq Sid] in
theorem process_bound (sid : Sid) (encS : ProbComp P.EncCoins) (mem : ReceiverCore.Memory P)
    (msg : FS.Message P) : IsQueryBounded (ReceiverRuntime.process sid encS mem msg) (activationBudget P) := by
  unfold ReceiverRuntime.process
  refine (send_bound sid encS {mem with rOut := some (FS.ReceiverExchange.encode msg)} _).bind
    (m := 8 + (coreBudget P * 4 + 1)) ?_
  rintro ⟨r,m⟩
  dsimp only
  split
  · have h₁ (K : P.Flight1) : IsQueryBounded (ReceiverRuntime.readFirst sid K) 4 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (readNative_bound sid .first _)
    have h₂ (d h : BitVec P.wb) : IsQueryBounded (ReceiverRuntime.readChallenge sid (d,h)) 4 :=
      (readNative_bound sid .challenge _).bind (m := 0) fun _ => .pure _ 0
    refine IsCostBounded.mono (n := 4 + (4 + (coreBudget P * 4 + 1))) ?_ (by omega)
    refine (h₁ _).bind (m := 4 + (coreBudget P * 4 + 1)) fun d =>
      (h₂ d _).bind (m := coreBudget P * 4 + 1) fun ρ =>
      (send_bound sid encS _ (.f3 ρ)).bind (m := 1) ?_
    rintro ⟨out,t⟩
    rcases out with _ | f
    · exact .pure _ _
    cases f <;> try exact .pure _ _
    simp only [ReceiverWriteSource.installThenRelease]
    split
    · exact .pure _ _
    · exact (receiverInstall_bound _).bind (m := 0) fun ok => by
        cases ok <;> exact .pure _ _
  · exact .pure _ _

omit [DecidableEq Sid] in
theorem step_bound (sid : Sid) (encS : ProbComp P.EncCoins) (q : Schedule P) (m : Memory P) :
    IsQueryBounded (ReceiverRuntime.step sid encS q m) (activationBudget P) := by
  cases q with
  | read => exact .pure _ _
  | inject i msg =>
    by_cases hi : i = 1
    · simpa only [ReceiverRuntime.step, hi, ite_true] using
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (process_bound sid encS m.core msg)
    · simp only [ReceiverRuntime.step, hi, ite_false]
      exact .pure _ _
  | deliver i =>
    by_cases hi : i = 0
    · cases hm : m.inbox with
      | none => simp only [ReceiverRuntime.step, hi, ite_true, hm]; exact .pure _ _
      | some msg =>
        simpa only [ReceiverRuntime.step, hi, ite_true, hm] using
          (OracleComp.isCostBounded_map_iff _ _ _).mpr (process_bound sid encS m.core msg)
    · simp only [ReceiverRuntime.step, hi, ite_false]
      exact .pure _ _

omit [DecidableEq Sid] in
theorem process_install_bound (sid : Sid) (encS : ProbComp P.EncCoins) (mem : ReceiverCore.Memory P)
    (msg : FS.Message P) :
    IsCostBounded (cost .install) (ReceiverRuntime.process sid encS mem msg) 1 := by
  have hs (x : FS.Message P) : IsCostBounded (cost .install)
      (ProbOracleComp.simulate (ReceiverRuntime.coreInterpret sid)
        (ReceiverCore.send encS {mem with rOut := some (FS.ReceiverExchange.encode x)}
          (FS.ReceiverExchange.encode x))) 0 := by
    apply ProbOracleComp.isCostBounded_simulate (cost := fun _ => 0) (cost' := callCost .install)
    · exact coreInterpret_cost .install sid
    · exact IsCostBounded.of_forall_cost_eq_zero (fun q => by cases q <;> rfl) _
  cases msg with
  | keys K => exact process_any_keys_install sid encS mem K
  | response f | correction f | payload f =>
    unfold ReceiverRuntime.process
    refine IsCostBounded.mono (n := 0) ?_ (by decide)
    refine (hs _).bind (m := 0) ?_
    rintro ⟨r,m⟩
    exact .pure _ 0

omit [DecidableEq Sid] in
theorem step_install_bound (sid : Sid) (encS : ProbComp P.EncCoins) (q : Schedule P) (m : Memory P) :
    IsCostBounded (cost .install) (ReceiverRuntime.step sid encS q m) 1 := by
  cases q with
  | read => exact .pure _ _
  | inject i msg =>
    by_cases hi : i = 1
    · simpa only [ReceiverRuntime.step, hi, ite_true] using
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (process_install_bound sid encS m.core msg)
    · simp only [ReceiverRuntime.step, hi, ite_false]
      exact .pure _ _
  | deliver i =>
    by_cases hi : i = 0
    · cases hm : m.inbox with
      | none => simp only [ReceiverRuntime.step, hi, ite_true, hm]; exact .pure _ _
      | some msg =>
        simpa only [ReceiverRuntime.step, hi, ite_true, hm] using
          (OracleComp.isCostBounded_map_iff _ _ _).mpr (process_install_bound sid encS m.core msg)
    · simp only [ReceiverRuntime.step, hi, ite_false]
      exact .pure _ _
end QromOT.BatchOT.Global.CertifiedSimReceiver
