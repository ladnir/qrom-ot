import QromOT.Global.Receiver.HybridSource
import QromOT.Global.Receiver.Shadow
import QromOT.Global.Receiver.HybridReply
import CslibFrontier.Crypto.Protocols.UC.Quantum.Potential

/-! # Stateful classical FS scheduling around an internal sender response -/
noncomputable section
namespace QromOT.BatchOT.Global.ReceiverFSContext

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq ReceiverHybridSource Programmable FourPort

variable {P : Params} {a b : ℕ}

inductive ClassicalQuery (P : Params)
  | deliver (i : Fin 2)
  | read (i : Fin 2)
  | inject (i : Fin 2) (m : FS.Message P)

def ClassicalQuery.native : ClassicalQuery P → FS.Query P
  | .deliver i => .deliver i
  | .read i => .read i
  | .inject i m => .inject i m

abbrev Reply (P : Params) := Option (P.Flight4 × P.L)
abbrev ImportsL (P : Params) (a b : ℕ) := ReceiverShadow.Lends P P.Flight1 a b
abbrev ImportsSpec (P : Params) := ReceiverShadow.Replies P P.Flight1 (Reply P)
abbrev ExportsL (P : Params) (a b : ℕ) :=
  Sum.elim (Sum.elim (LP P) (fun _ : ClassicalQuery P => Empty)) (PublicLend a b)
abbrev ExportsSpec (P : Params) :=
  execSpec 2 (BatchInput P) (OTOutput P.Output) (ClassicalQuery P) (Option (FS.Message P)) ⊕ₒ PublicSpec

abbrev Closed (V : Type) := QPorts V (fun _ : Empty => Empty) OracleSpec.empty

/-- This restriction merely rules out the four coherent local hash commands.
Classical requests still run the actual FS network handler. -/
def baseNetwork (q : ClassicalQuery P) (s : FS.State P) :
    ProbOracleComp (Closed (Empty ⊕ Empty)) (FS.Step P) := by
  cases q
  · exact FS.network {1} (.deliver ‹Fin 2›) s
  · exact FS.network {1} (.read ‹Fin 2›) s
  · exact FS.network {1} (.inject ‹Fin 2› ‹FS.Message P›) s

def liftDevice {V : Type} (a b : ℕ) :
    (q : QOp V ⊕ (Σ _ : Empty, Empty ↪ V)) →
      ProbOracleComp (QPorts V (ImportsL P a b) (ImportsSpec P)) (Closed V q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (ImportsL P a b) (ImportsSpec P)) (.inl op)
  | .inr ⟨i,_⟩ => nomatch i

def keyCall (a b : ℕ) (K : P.Flight1) :
    ProbOracleComp (QPorts (Empty ⊕ Empty) (ImportsL P a b) (ImportsSpec P)) (Reply P) :=
  ProbOracleComp.query (spec := QPorts (Empty ⊕ Empty) (ImportsL P a b) (ImportsSpec P))
    (.inr ⟨.inl (.inr K), (Function.Embedding.ofIsEmpty : Empty ↪ Empty ⊕ Empty)⟩)

/-- Record the complete internal sender reply. Packet and tags are public
in the response; Δ stays private for the ordinary correction/payload path. -/
def recordReply (s : FS.State P) (K : P.Flight1) (res : P.Flight4 × P.L) : FS.Step P :=
  let out := some (.response res.1)
  (out, {s with sender := some res, fromSender := out, fromReceiver := some (.keys K)})

def network (a b : ℕ) (q : ClassicalQuery P) (s : FS.State P) :
    ProbOracleComp (QPorts (Empty ⊕ Empty) (ImportsL P a b) (ImportsSpec P)) (FS.Step P) :=
  match responseKeys s q.native with
  | none => ProbOracleComp.simulate (liftDevice a b) (baseNetwork q s)
  | some K => do
    match ← keyCall a b K with
    | none => pure (none,s)
    | some res => pure (recordReply s K res)

/-- The FS scheduling context extends the query-only core with the full
native party state, including pending inputs and both network mailboxes. -/
def context (initial : ProbComp (FS.State P)) :
    QMachine Empty (ImportsL P a b) (ImportsSpec P) (ExportsL P a b) (ExportsSpec P) where
  State := FS.State P
  init := initial
  handle
    | .inl (.inl (i,x)) => fun s => pure (FS.party {1} i x s)
    | .inl (.inr q) => network a b q
    | .inr .eval => fun s => do
      let out ← ProbOracleComp.query
        (spec := QPorts (Empty ⊕ Fin (a+b)) (ImportsL P a b) (ImportsSpec P))
        (.inr ⟨.inr .eval, Function.Embedding.inr⟩)
      return (out,s)

theorem network_no_trigger (a b : ℕ) (q : ClassicalQuery P) (s : FS.State P)
    (h : responseKeys s q.native = none) :
    network a b q s = ProbOracleComp.simulate (liftDevice a b) (baseNetwork q s) := by
  rw [network,h]

theorem network_trigger (a b : ℕ) (q : ClassicalQuery P) (s : FS.State P) (K : P.Flight1)
    (h : responseKeys s q.native = some K) :
    network a b q s = (do
      match ← keyCall a b K with
      | none => pure (none,s)
      | some res => pure (recordReply s K res)) := by
  rw [network,h]

/-- The checked real response is exactly what this context records when
the internal key port implements the honest packet-and-digest source. -/
theorem record_native_reply (q : ClassicalQuery P) (s : FS.State P) (K : P.Flight1)
    (h : responseKeys s q.native = some K) :
    baseNetwork q s = pure (recordReply s K (reply s K (source s K).2)) := by
  cases q <;> exact network_response s _ K h

/-- Successful internal delivery disables future key triggers. In
particular, repeated injection cannot replace the stored Δ. -/
theorem no_second_response (q : ClassicalQuery P) (s : FS.State P) (K : P.Flight1)
    (res : P.Flight4 × P.L) :
    responseKeys (recordReply s K res).2 q.native = none := by
  exact responseKeys_of_sent _ res rfl q.native

private theorem baseNetwork_pure (q : ClassicalQuery P) (s : FS.State P) :
    ∃ out, baseNetwork q s = pure out := by
  cases q <;> first | exact ⟨_,rfl⟩ | (rename_i i _; fin_cases i <;> exact ⟨_,rfl⟩)

/-- Installing the honest reply oracle recovers the native FS network step
on every classical command, including invalid scheduling choices. -/
theorem network_honest (a b : ℕ) (q : ClassicalQuery P) (s : FS.State P)
    (interpret : (call : QOp (Empty ⊕ Empty) ⊕
        (Σ i, ImportsL P a b i ↪ Empty ⊕ Empty)) →
      ProbOracleComp (Closed (Empty ⊕ Empty))
        ((QPorts (Empty ⊕ Empty) (ImportsL P a b) (ImportsSpec P)) call))
    (honest : ∀ K, ProbOracleComp.simulate interpret (keyCall a b K) =
      pure (some (reply s K (source s K).2))) :
    ProbOracleComp.simulate interpret (network a b q s) = baseNetwork q s := by
  cases hk : responseKeys s q.native with
  | none =>
    obtain ⟨out, he⟩ := baseNetwork_pure q s
    rw [network_no_trigger a b q s hk, he, ProbOracleComp.simulate_pure, ProbOracleComp.simulate_pure]
  | some K =>
    rw [network_trigger a b q s K hk, record_native_reply q s K hk,
      ProbOracleComp.simulate_bind, honest K, pure_bind, ProbOracleComp.simulate_pure]

/-- A wide oracle call is the only charged activation, in either interface. -/
def publicCost : ((Fin 2 × BatchInput P) ⊕ ClassicalQuery P) ⊕ Public → ℕ
  | .inr _ => 1
  | .inl _ => 0

open OracleComp (IsCostBoundedWithPotential)

private theorem context_cost (initial : ProbComp (FS.State P))
    (i : ((Fin 2 × BatchInput P) ⊕ ClassicalQuery P) ⊕ Public) (s : FS.State P) :
    IsCostBoundedWithPotential (portCost (LE := ImportsL P a b)
      (ReceiverShadow.publicCost (P := P) (K := P.Flight1))) (fun _ => 0)
        (((context (a := a) (b := b) initial).handle i).run s) (publicCost i) := by
  rcases i with (⟨i,x⟩ | q) | ⟨⟩
  · exact .pure _ 0 le_rfl
  · change IsCostBoundedWithPotential _ _ (network a b q s) 0
    cases h : responseKeys s q.native with
    | none =>
      obtain ⟨out, he⟩ := baseNetwork_pure q s
      rw [network_no_trigger a b q s h, he, ProbOracleComp.simulate_pure]
      exact .pure _ 0 le_rfl
    | some K =>
      rw [network_trigger a b q s K h]
      exact .liftBind _ _ 0 (fun r => by cases r <;> exact .pure _ 0 le_rfl)
  · exact .liftBind _ _ 0 (fun _ => .pure _ 0 le_rfl)

/-- Compiling an arbitrary environment through the FS context preserves the
wide coherent query budget exactly. Classical commands, including the
internal key activation, are free in this count. -/
theorem linked_public_cost {W α : Type} (initial : ProbComp (FS.State P))
    (Z : ProbOracleComp (QPorts W (ExportsL P a b) (ExportsSpec P)) α) {Q : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (publicCost (P := P))) Z Q) :
    OracleComp.IsCostBounded (portCost (ReceiverShadow.publicCost (P := P) (K := P.Flight1)))
      (((context (a := a) (b := b) initial).host W).link Z) Q := by
  simpa only [Nat.add_zero] using
    QMachine.isCostBounded_host_link_of_potential (context (a := a) (b := b) initial) W
      (fun _ => 0) 0 (fun _ _ => le_rfl)
      (fun q s => by simpa only [Nat.add_zero] using context_cost (a := a) (b := b) initial q s) hQ

/-- The context consumes the entire external schedule. After linking it,
the inner experiment sees an ordinary adaptive caller on its own exact
ports and with the same public query budget. -/
theorem run_comp {O W Ref α : Type} [Wires O] [Wires W] [Fintype Ref] [DecidableEq Ref]
    (initial : ProbComp (FS.State P))
    (core : QMachine O (fun _ : Empty => Empty) OracleSpec.empty (ImportsL P a b) (ImportsSpec P))
    (Z : ProbOracleComp (QPorts W (ExportsL P a b) (ExportsSpec P)) α)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ((context initial).comp core).run Z ρ =
      core.run (((context initial).host W).link Z) (zeroExtend ρ (Wires.card Empty)) :=
  QMachine.run_comp (context initial) core Z ρ

section Honest

open FixedTables
variable {Sid : Type} [DecidableEq Sid]

/-- Condition on the complete bank and honest tape. This is the stock
setup-backed scheduler with the genuine digest as its private write
request and the native F4/Δ as its reply upon success. -/
def honestCore (L : Layout P Sid a b) (sid : Sid) (T : Sid → Tables P) (tape : FS.State P) :=
  let st := readTables tape (T sid)
  ReceiverHybridReply.publicScheduler L (pure T) sid (source st)
    (fun K ok => if ok then some (reply st K (source st K).2) else none) id

/-- At the first effective request the trusted write installs the existing
binding digest. It consumes the write authorization but leaves the whole
bank unchanged and returns the native FS response and Δ. -/
theorem honestCore_key (L : Layout P Sid a b) (sid : Sid) (T : Sid → Tables P) (tape : FS.State P)
    (K : P.Flight1) (ot : Unit × BatchState P) (g : State P Sid)
    (hg : g.tables = T) (fresh : g.registered sid = none) (unused : g.spent sid = false) :
    let st := readTables tape (T sid)
    (((honestCore L sid T tape).handle (.inl (.inr K))).run (ot,g)) =
      pure (some (reply st K (source st K).2),
        (ot,{g with
          registered := Function.update g.registered sid (some .receiver),
          spent := Function.update g.spent sid true})) := by
  dsimp only
  let st := readTables tape (T sid)
  let c := Batch.receiver (source st K).1 (source st K).2
  have hwrite : installFresh g sid c = (true,{g with
      registered := Function.update g.registered sid (some .receiver),
      spent := Function.update g.spent sid true}) := by
    rw [installFresh_success _ _ _ fresh unused]
    simp only [register, fresh, Option.isNone_none, ite_true]
    simp [program, unused, c, Batch.role, Batch.apply, source, st, readTables, hg, Function.update_eq_self]
  change pure ((if (installFresh g sid c).1 then some (reply st K (source st K).2) else none),
    (ot,(installFresh g sid c).2)) = _
  rw [hwrite]
  rfl

end Honest
end QromOT.BatchOT.Global.ReceiverFSContext
