import EchoOT.BatchOT.Global.ReceiverSaltBound
import EchoOT.BatchOT.Global.WriteExecution

/-! # Salt-slice hybrids for the receiver's atomic packet write

The private continuation consumes the first effective trigger and may depend on
the salt, the receiver's adaptive request, and the sampled tables. Before that
trigger the environment has direct coherent access to the entire public bank.
After it both worlds execute the same continuation and expose its updated bank.
-/
noncomputable section
namespace EchoOT.BatchOT.Global.ReceiverShadow

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Probability
open EchoOT.BatchOTq Programmable FourPort SessionRouting
variable {P : Params} {Sid K V : Type} {a b : ℕ} [DecidableEq Sid]

abbrev Reg := (Empty ⊕ Empty) ⊕ Empty
abbrev Lends (P : Params) (K : Type) (a b : ℕ) :=
  Sum.elim (Sum.elim (LP P) (fun _ : K => Empty)) (PublicLend a b)
abbrev Replies (P : Params) (K V : Type) :=
  execSpec 2 (BatchInput P) (OTOutput P.Output) K V ⊕ₒ PublicSpec
abbrev Fire (P : Params) (Sid K V : Type) := K → State P Sid → V × State P Sid

structure RunState (P : Params) (Sid K V : Type) (a b : ℕ) where
  ot : BatchState P
  g : State P Sid
  before : Option (Word a → Word b)
  fire : Fire P Sid K V

def machine (L : Layout P Sid a b) (_sid : Sid)
    (init : ProbComp (RunState P Sid K V a b)) :
    QMachine Reg (fun _ : Empty => Empty) OracleSpec.empty (Lends P K a b) (Replies P K V) where
  State := RunState P Sid K V a b
  init := init
  handle
    | .inl (.inl (i,x)) => fun s =>
      if i ∈ WriteExecution.receiverCorrupt then pure (none,s)
      else
        let r := inputStep i x s.ot
        pure (r.1,{s with ot := r.2})
    | .inl (.inr k) => fun s =>
      let r := s.fire k s.g
      pure (r.1,{s with g := r.2, before := none})
    | .inr .eval => fun s => do
      WriteExecution.evalOn Function.Embedding.inr (xorGate (s.before.getD (answer L s.g)))
      pure ((),s)

/-- Only wide public oracle calls contribute to this query budget. -/
def publicCost : ((Fin 2 × BatchInput P) ⊕ K) ⊕ Public → ℕ
  | .inr _ => 1
  | .inl _ => 0

def plain (st : State P Sid) (ot : BatchState P) (make : P.Salt → Fire P Sid K V)
    (n : P.Salt) : RunState P Sid K V a b :=
  ⟨ot,st,none,make n⟩

def shadow (L : Layout P Sid a b) (sid : Sid) (st : State P Sid) (ot : BatchState P)
    (U : P.BindTable) (make : P.Salt → Fire P Sid K V) (n : P.Salt) :
    RunState P Sid K V a b :=
  { plain (a := a) (b := b) st ot make n with before := some (answer L (ReceiverSaltBound.withBind st sid
      (Receiver.Bind.gateA (st.tables sid).bind U n))) }

def Related (L : Layout P Sid a b) (sid : Sid)
    (s t : P.Salt → RunState P Sid K V a b) : Prop :=
  ∃ st ot U make, s = shadow L sid st ot U make ∧ t = plain st ot make

theorem coupled (L : Layout P Sid a b) (sid : Sid) (init : ProbComp (RunState P Sid K V a b)) :
    (machine L sid init).HandlerCoupled 2 (Related L sid) publicCost := by
  intro q A B h
  obtain ⟨st,ot,U,make,rfl,rfl⟩ := h
  rcases q with (⟨i,x⟩ | k) | ⟨⟩
  · by_cases hi : i ∈ WriteExecution.receiverCorrupt
    · simp only [machine, StateT.run, hi, ite_true]
      exact .ret _ _ (Or.inl ⟨⟨none,fun _ => ⟨rfl,rfl⟩⟩,st,ot,U,make,rfl,rfl⟩)
    · simp only [machine, StateT.run, hi, ite_false]
      exact .ret _ _ (Or.inl ⟨⟨(inputStep i x ot).1,fun _ => ⟨rfl,rfl⟩⟩,st,(inputStep i x ot).2,U,make,rfl,rfl⟩)
  · exact .ret _ _ (Or.inr rfl)
  · exact .query (q := 0) Function.Embedding.inr _ _ _ _
      (ReceiverSaltBound.openingShadowEnergy L st sid U)
      (.ret _ _ (Or.inl ⟨⟨(),fun _ => ⟨rfl,rfl⟩⟩,st,ot,U,make,rfl,rfl⟩))

/-- Draw a private salt independently after sampling the common tables and
private coins. The continuation for a given salt can still react to any key
chosen by the environment after its earlier coherent queries. -/
def initial {Ξ : Type} [Nonempty P.Salt] (coins : ProbComp Ξ)
    (family : Ξ → P.Salt → RunState P Sid K V a b) :
    ProbComp (RunState P Sid K V a b) := do
  let x ← coins
  let n ← ProbComp.uniform P.Salt
  return family x n

omit [DecidableEq Sid] in
theorem initial_eval {Ξ : Type} [Nonempty P.Salt] (coins : ProbComp Ξ)
    (family : Ξ → P.Salt → RunState P Sid K V a b) :
    (initial coins family).eval = coins.eval.bind fun x =>
      (Cslib.Probability.PMF.uniformOfFintype P.Salt).map (family x) := by
  simp only [initial,ProbComp.eval_bind,ProbComp.eval_pure,ProbComp.eval_uniform,PMF.map, Function.comp_def]

set_option maxHeartbeats 1600000 in
/-- One side of the salt-slice hybrid. No running-time budget is used in this
statistical estimate. The environment can stop before the write or call again
afterwards. The initial density operator can contain an entangled reference. -/
theorem shadow_distance [Nonempty P.Salt] (L : Layout P Sid a b) (sid : Sid)
    {Ξ W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (coins : ProbComp Ξ) (st : Ξ → State P Sid) (U : Ξ → P.BindTable)
    (make : Ξ → P.Salt → Fire P Sid K V)
    (Z : ProbOracleComp (QPorts W (Lends P K a b) (Replies P K V)) α) {Q : ℕ}
    (hQ : OracleComp.IsCostBounded (portCost (publicCost (P := P) (K := K))) Z Q)
    (ρ : DeviceState (Wires.card W) Ref Unit) (E : Set α) :
    |(((machine L sid (initial coins (fun x => shadow L sid (st x) {} (U x) (make x)))).run Z ρ).toOuterMeasure E).toReal -
     (((machine L sid (initial coins (fun x => plain (st x) {} (make x)))).run Z ρ).toOuterMeasure E).toReal| ≤
      2 * Q / √(Fintype.card P.Salt) := by
  let A := fun x => shadow L sid (st x) {} (U x) (make x)
  let B : Ξ → P.Salt → RunState P Sid K V a b := fun x => plain (st x) {} (make x)
  have h := QMachine.abs_sub_run_withInit_le (M := machine L sid (initial coins A))
    (coupled L sid _) (by norm_num) Z hQ coins.eval A B
    (fun x => ⟨_,_,_,_,rfl,rfl⟩) (initial coins A) (initial coins B)
    (initial_eval coins A) (initial_eval coins B) ρ E
  change |(((machine L sid (initial coins A)).run Z ρ).toOuterMeasure E).toReal -
    (((machine L sid (initial coins B)).run Z ρ).toOuterMeasure E).toReal| ≤ _
  rw [mul_comm 2 (Q : ℝ)]
  exact h

end EchoOT.BatchOT.Global.ReceiverShadow
