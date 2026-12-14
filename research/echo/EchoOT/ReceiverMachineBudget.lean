module

public import EchoOT.ReceiverMachinePorts
import all EchoOT.ReceiverMachinePorts
import all EchoOT.ReceiverMachine
import all EchoOT.LocalUC

/-!
# An activation budget for the split-echo simulator

Each classical address read, programmed entry, party call, or scheduler call counts once.
The simulator's proof program has its own bound on every branch. A single hostile
network request adds at most five other calls. Its request index and packet contents
do not affect this bound.
-/
public section
namespace EchoOT.ReceiverMachine.Budget
variable {K A V M X Y : Type}

inductive Calls : Program K A V M X → ℕ → Prop where
  | done (x : X) : Calls (.done x) 0
  | mr (k : K) (next : K → _) (h : ∀ v, Calls (next v) t) : Calls (.mr k next) (t+1)
  | proof {Y : Type} {action : ProofInterface.Action A V true Y} {next : Y → _}
      (h : action.within k) (tail : ∀ y, Calls (next y) t) : Calls (.proof action next) (k+t)
  | choose (b : Bool) (h : Calls p k) : Calls (.choose b p) (k+1)
  | release (next : Ideal.Readiness → _) (h : ∀ r, Calls (next r) k) : Calls (.release next) (k+1)
  | poll (next : Option (Ideal.Output M) → _) (h : ∀ r, Calls (next r) k) : Calls (.poll next) (k+1)
  | weaken (h : Calls p k) (le : k ≤ t) : Calls p t

theorem Calls.bind {p : Program K A V M X} {k t : ℕ} (h : Calls p k) (f : X → Program K A V M Y)
    (tail : ∀ x, Calls (f x) t) : Calls (p.bind f) (k+t) := by
  induction h with
  | done x => simpa [Program.bind] using tail x
  | mr k next h ih => simpa [Program.bind, Nat.succ_add] using Calls.mr k _ ih
  | proof act after ih => simpa [Program.bind, Nat.add_assoc] using Calls.proof act ih
  | choose b h ih => simpa [Program.bind, Nat.succ_add] using Calls.choose b ih
  | release next h ih => simpa [Program.bind, Nat.succ_add] using Calls.release _ ih
  | poll next h ih => simpa [Program.bind, Nat.succ_add] using Calls.poll _ ih
  | weaken h le ih => exact ih.weaken (by omega)

section Machine
variable (P : Real.Primitives K) (S : ProofInterface.Scheme A V (ProofInterface.Statement P)
  (ProofInterface.Witness P) P.Proof P.ProofCoins X) (tape : Tape P X) (z : P.Message)

theorem sync_calls (s : State P) : Calls (A := A) (V := V) (sync P tape z s) 2 := by
  unfold sync
  split <;> try exact (Calls.done _).weaken (by decide)
  apply Calls.release
  intro status
  cases status <;> try exact (Calls.done _).weaken (by decide)
  apply Calls.poll
  rintro (_ | (_ | _)) <;> exact Calls.done _

variable [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge]
variable (k : ℕ) (proofBudget : ∀ stmt, (S.simulate stmt tape.proofCoins).within k)

include proofBudget in
theorem deliver_calls (s : State P) (packet : Real.FromReceiver P) :
    Calls (deliver P S tape z s packet) (max (k+2) 3) := by
  unfold deliver
  split <;> try exact (Calls.done _).weaken (by omega)
  · split
    · exact (Calls.done _).weaken (by omega)
    · apply Calls.weaken (k := k + 2) _ (le_max_left _ _)
      apply Calls.mr
      intro h₁
      apply Calls.mr
      intro h₀
      simpa using (Calls.proof (proofBudget _) (fun _ => Calls.done _))
  · split
    · exact (Calls.done _).weaken (by omega)
    · exact (Calls.choose _ (sync_calls P tape z _)).weaken (le_max_right _ _)

include proofBudget in
theorem request_calls (s : State P) (q : Network.Query P) :
    Calls (netStep P S tape z s q) (k+5) := by
  unfold netStep
  apply Calls.weaken (k := 2 + max (k+2) 3) _ (by omega)
  apply (sync_calls P tape z s).bind
  intro current
  cases q <;> dsimp only <;> try exact (Calls.done _).weaken (by omega)
  · split
    · exact (Calls.done _).weaken (by omega)
    · simpa using (deliver_calls P S tape z k proofBudget _ _).bind _ (fun _ => Calls.done _)
  · split <;> exact (Calls.done _).weaken (by omega)
end Machine
end EchoOT.ReceiverMachine.Budget
