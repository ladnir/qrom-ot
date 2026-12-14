module

public import EchoOT.PackedInstance
public import EchoOT.ReceiverMachineClocks

/-!
# Native execution of one split-echo simulator request

The proof system's existing uniform action certificate supplies the clock budget. For
every adversarial network request, typed and native execution agree on the public
reply, private simulator state, both oracle tables and ideal OT state.
-/
public section
namespace EchoOT.PackedReceiverPorts
open LocalUC PackedInstance ReceiverMachine
variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (Q i)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : PackedInstance.Ports p B D)
attribute [local instance] Parameters.prime

abbrev Stmt (i : ℕ) := ReceiverSwitch.Statement (p.q i) (p.rows i) (p.dim i) (p.challenge i) (p.packing i)
abbrev Witness (i : ℕ) := ReceiverSwitch.PackedWitness (p.rows i) (p.challenge i) (p.packing i)

variable {codes : ProofInterface.Codecs p.Matrix Q V (Stmt p) (Witness p) Proof PC SC}
  {proverError simError : ℕ → NNReal}
  (eff : ProofInterface.Efficient codes B.proofSystem proverError simError)

theorem request (i : ℕ) (A : p.Matrix i) (ρ : Tape (primitives p B i A) (SC i))
    (s : State (primitives p B i A)) (q : Network.Query (primitives p B i A))
    (cursor : ReceiverMachine.Ports.Live D i (instanceAt p B D ports) A)
    (enough : eff.simulate.actions i + 5 ≤ cursor.sideLeft) :
    let j := netStep (primitives p B i A) (B.proofSystem i A) ρ (fun _ => false) s q
    let (answer,t) := ReceiverMachine.Ports.run D i (instanceAt p B D ports) A cursor j
    (answer,D.tables i t.table,t.endpoint) = j.run (D.tables i cursor.table) cursor.endpoint ∧
      ReceiverMachine.Budget.live D i (instanceAt p B D ports) A cursor j ∧
      t.next = cursor.next ∧ t.envLeft = cursor.envLeft ∧
      cursor.sideLeft ≤ t.sideLeft + (eff.simulate.actions i + 5) := by
  let j := netStep (primitives p B i A) (B.proofSystem i A) ρ (fun _ => false) s q
  have cap : ReceiverMachine.Budget.Calls j (eff.simulate.actions i + 5) :=
    ReceiverMachine.Budget.request_calls _ _ _ _ _ (fun stmt => eff.simulate.halts i (A,stmt,ρ.proofCoins)) s q
  exact ⟨ReceiverMachine.Ports.run_projects D i (instanceAt p B D ports) A cursor j,
    ReceiverMachine.Budget.all_ports_live D i (instanceAt p B D ports) A (p := j) cap cursor enough⟩

omit [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [∀ i, DecidableEq (Q i)] in
theorem request_budget_poly :
    Cslib.PolynomiallyBounded (fun i => eff.simulate.actions i + 5) :=
  eff.simulate.actions_polynomial.add (Cslib.PolynomiallyBounded.const 5)

end EchoOT.PackedReceiverPorts
