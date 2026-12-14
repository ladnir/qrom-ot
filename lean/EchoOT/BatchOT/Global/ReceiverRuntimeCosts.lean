import EchoOT.BatchOT.Global.ReceiverRuntime

/-! # Actual setup calls of a runtime receiver keys activation -/

noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverRuntimeCosts

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact Programmable ReceiverRuntime SessionRouting
open OracleComp (IsCostBounded)

variable {P : Params} {Sid : Type} [Session Sid]

inductive Charge | eval | install

def Charge.read : Charge → ℕ | .eval => 1 | .install => 0
def Charge.write : Charge → ℕ | .eval => 0 | .install => 1

abbrev Call (P : Params) (Sid : Type) [Session Sid] :=
  QOp (W P Sid) ⊕ (Σ g : RoutedNetQ 2 (BatchInput P) (ReceiverWrite.Back P) ⊕ Public,
    Sum.elim (NetworkL P) (PublicLend (GlobalLayout.addressBits P Sid) (GlobalLayout.answerBits P)) g ↪ W P Sid)

/-- Charge only the specified call. The install count is on the simulator's
actual backdoor requests, which each generate one scoped setup activation. -/
abbrev callCost (c : Charge) : Call P Sid → ℕ
  | .inr ⟨.inr .eval,_⟩ => c.read
  | .inr ⟨.inl (.inr (.inr _)),_⟩ => c.write
  | _ => 0

abbrev cost (c : Charge) : ℕ ⊕ Call P Sid → ℕ := Sum.elim (fun _ => 0) (callCost c)

private theorem charge_query (c : Charge) (q : Call P Sid) :
    IsCostBounded (cost c) (ProbOracleComp.query (spec := RuntimeSpec P Sid) q) (callCost c q) :=
  IsCostBounded.query (Sum.inr q)

/-- An executable classical read charges exactly one public coherent call and no
write request. The caller device separately loads, measures and clears scratch. -/
theorem readNative_cost (c : Charge) (sid : Sid) (h : HashPort) (x : Word (h.inputBits P)) :
    IsCostBounded (cost c) (readNative sid h x) c.read := by
  unfold readNative ReceiverBasisRead.readPublic ReceiverBasisRead.readWord
  apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
  rw [← Nat.zero_add c.read]
  let e : ReceiverRuntime.Reg P Sid ↪ W P Sid := Function.Embedding.inl
  refine (charge_query c (.inl ⟨_,e,.unitary (OracleLayout.xorConstGate (Fin.append (GlobalLayout.encode sid h x) 0))⟩)).bind
    (n := 0) (m := c.read) fun _ => ?_
  refine (charge_query c (.inr ⟨.inr .eval,e⟩)).bind (n := c.read) (m := 0) fun _ => ?_
  refine (charge_query c (.inl ⟨_,e,.measure⟩)).bind (n := 0) (m := 0) fun measured => ?_
  exact (charge_query c (.inl ⟨_,e,.unitary (OracleLayout.xorConstGate measured)⟩)).bind
    (n := 0) (m := 0) fun _ => .pure _ 0

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] in
theorem readFirst_cost (c : Charge) (sid : Sid) (x : P.Flight1) :
    IsCostBounded (cost c) (readFirst sid x) c.read :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (readNative_cost c sid .first _)

omit [Nonempty P.Table] [Nonempty P.Offset] in
theorem readChallenge_cost (c : Charge) (sid : Sid) (x : FS.Digests P) :
    IsCostBounded (cost c) (readChallenge sid x) c.read := by
  unfold readChallenge
  simpa only [Nat.add_zero] using (readNative_cost c sid .challenge (code _ x)).bind (m := 0)
    (fun _ => IsCostBounded.pure _ 0)

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] in
private theorem install_cost (c : Charge) (req : ReceiverWrite.RequestWrite P) :
    IsCostBounded (cost c) (install (Sid := Sid) req) c.write := by
  unfold install callNet
  exact (charge_query c _).bind (n := c.write) (m := 0) fun _ => .pure _ 0

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset] in
private theorem ideal_cost (c : Charge) (q : Receiver.Sim.FQ P) :
    IsCostBounded (cost c) (callIdeal (Sid := Sid) q) 0 := by
  rcases q with ⟨i,x⟩ | x
  · cases x <;> unfold callIdeal callNet <;> exact (charge_query c _).bind (n := 0) (m := 0) fun _ => .pure _ 0
  · unfold callIdeal callNet
    exact (charge_query c _).bind (n := 0) (m := 0) fun _ => .pure _ 0

omit [Nonempty P.Seed] [Nonempty P.Offset] in
open RoutedOracle in
theorem coreInterpret_cost (c : Charge) (sid : Sid)
    (q : QOp Empty ⊕ (Σ g, ReceiverCore.Lend P g ↪ Empty)) :
    IsCostBounded (cost c) (coreInterpret sid q) c.read := by
  rcases q with op | ⟨q,e⟩
  · exact (charge_query c _ : IsCostBounded (cost c) _ 0).mono (Nat.zero_le _)
  rcases q with q | (q | q)
  · exact (ideal_cost (Sid := Sid) c q).mono (Nat.zero_le _)
  · cases q with
    | read x =>
      apply (readNative_cost c sid .main (code _ x)).bind (m := 0) (fun _ => IsCostBounded.pure _ 0)
    | query => exact .pure _ _
  · cases q with
    | read x =>
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (readNative_cost c sid .bind _)
    | query => exact .pure _ _

omit [Nonempty P.Seed] [Nonempty P.Offset] in
private theorem core_route_unit (c : Charge) (sid : Sid)
    (q : QOp Empty ⊕ (Σ g, RO.lend P g ↪ Empty)) :
    IsCostBounded (cost c) (ProbOracleComp.simulate (coreInterpret sid) (ReceiverCore.oracle q)) c.read := by
  rcases q with op | ⟨q,e⟩
  · erw [ReceiverCore.oracle, ProbOracleComp.simulate_query]
    exact coreInterpret_cost c sid _
  · cases q <;> erw [ReceiverCore.oracle, ProbOracleComp.simulate_query] <;> exact coreInterpret_cost c sid _

def f4Budget (P : Params) : ℕ := 5 * Fintype.card P.Row + Fintype.card P.Check + 3

omit [Nonempty P.Seed] in
theorem f4_cost (c : Charge) (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (K : P.Flight1) (ρ : P.Seed) (opp : P.Check → ZMod 2) :
    IsCostBounded (cost c) (ProbOracleComp.simulate (coreInterpret sid)
      (ProbOracleComp.simulate ReceiverCore.oracle
        (readReceiverF4 encS mem.r mem.η mem.ξ K ρ opp))) (c.read * f4Budget P) := by
  rw [ProbOracleComp.simulate_simulate]
  apply ProbOracleComp.isCostBounded_simulate (cost := fun _ => c.read) (cost' := callCost c)
    (handler := fun q => ProbOracleComp.simulate (coreInterpret sid) (ReceiverCore.oracle q))
  · exact core_route_unit c sid
  cases c with
  | eval =>
    rw [Charge.read,one_mul]
    exact (readReceiverF4_isBounded encS mem.r mem.η mem.ξ K ρ opp).of_le fun q => by
      cases q <;> simp
  | install =>
    rw [Charge.read,zero_mul]
    refine IsCostBounded.of_forall_cost_eq_zero (fun q => ?_) (readReceiverF4 (V := Empty) encS mem.r mem.η mem.ξ K ρ opp)
    cases q <;> rfl

/-- Pathwise cost of an actual eligible keys activation. Private sampling and
device gates have zero cost in these two setup-call budgets. -/
theorem process_keys_cost (c : Charge) (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (K : P.Flight1) (phase : mem.phase = .wait1) :
    IsCostBounded (cost c) (process sid encS mem (.keys K))
      (c.read + (c.read + (0 + (c.read * f4Budget P + (c.write + 0))))) := by
  rw [process_keys sid encS mem K phase]
  exact (readFirst_cost c sid K).bind fun d =>
    (readChallenge_cost c sid (d,mem.h)).bind fun ρ =>
      (ProbOracleComp.isCostBounded_sample (callCost c) _).bind fun opp =>
        (f4_cost c sid encS mem K ρ opp).bind fun f4 =>
          (install_cost c (Sid := Sid) (f4.1,mem.h)).bind fun _ => .pure _ 0

theorem process_keys_eval (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (K : P.Flight1) (phase : mem.phase = .wait1) :
    IsCostBounded (cost Charge.eval) (process sid encS mem (.keys K))
      (5 * Fintype.card P.Row + Fintype.card P.Check + 5) := by
  refine (process_keys_cost Charge.eval sid encS mem K phase).mono ?_
  simp only [Charge.read,Charge.write,one_mul,Nat.add_zero,Nat.zero_add,f4Budget]
  omega

theorem process_keys_install (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (K : P.Flight1) (phase : mem.phase = .wait1) :
    IsCostBounded (cost Charge.install) (process sid encS mem (.keys K)) 1 := by
  simpa only [Charge.read,Charge.write,zero_mul,Nat.zero_add,Nat.add_zero] using
    process_keys_cost Charge.install sid encS mem K phase

omit [Nonempty P.Seed] in
/-- The F4 read program makes no binding-domain query. Only the two FS reads
and the native main-table reads contribute to the public evaluation budget. -/
theorem f4_has_no_bind (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (K : P.Flight1) (ρ : P.Seed) (opp : P.Check → ZMod 2) :
    IsCostBounded (ReceiverSimPacket.bindCharge (P := P) (V := Empty))
      (readReceiverF4 encS mem.r mem.η mem.ξ K ρ opp) 0 := by
  have readBound (xs : List P.Addr) (T : P.Table) :
      IsCostBounded (ReceiverSimPacket.bindCharge (P := P) (V := Empty)) (readList xs T) 0 := by
    induction xs generalizing T with
    | nil => exact .pure _ _
    | cons x xs ih => exact (IsCostBounded.query _).bind (m := 0) fun _ => ih _
  unfold readReceiverF4 readEval readSet
  exact (readBound _ _).bind (m := 0) fun _ =>
    (readBound _ _).bind (m := 0) fun _ => .pure _ 0

/-- The public budget remains valid for repeated or out-of-phase keys. -/
theorem process_any_keys_eval (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (K : P.Flight1) :
    IsCostBounded (cost Charge.eval) (process sid encS mem (.keys K))
      (5 * Fintype.card P.Row + Fintype.card P.Check + 5) := by
  by_cases h : mem.phase = .wait1
  · exact process_keys_eval sid encS mem K h
  · rw [process_repeat_keys sid encS mem K h]
    exact .pure _ _

theorem process_any_keys_install (sid : Sid) (encS : ProbComp P.EncCoins)
    (mem : ReceiverCore.Memory P) (K : P.Flight1) :
    IsCostBounded (cost Charge.install) (process sid encS mem (.keys K)) 1 := by
  by_cases h : mem.phase = .wait1
  · exact process_keys_install sid encS mem K h
  · rw [process_repeat_keys sid encS mem K h]
    exact .pure _ _

end EchoOT.BatchOT.Global.ReceiverRuntimeCosts
