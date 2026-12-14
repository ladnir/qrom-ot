import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup
import CslibFrontier.Crypto.Protocols.UC.Quantum.ClosedRun
import EchoOT.BatchOT.Global.SetupPorts
import EchoOT.BatchOT.Global.ReceiverWrite

/-! # Public queries around a private write in one global execution -/
noncomputable section
namespace EchoOT.BatchOT.Global.WriteExecution

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR W : Type}
variable {ιG : Type} {LG : ℕ → ιG → Type} {GSpec : ιG → Type}
variable {O : ℕ → Type} {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type}
variable {LAdv : ℕ → AdvQ → Type} {κ : ℕ}

abbrev EnvPorts (n : ℕ) (In Out AdvQ AdvR W : Type) (LP : Fin n × In → Type)
    (LAdv : AdvQ → Type) {ιG : Type} (LG : ιG → Type) (GSpec : ιG → Type) :=
  QPorts W (Sum.elim (Sum.elim LP LAdv) LG) (execSpec n In Out AdvQ AdvR ⊕ₒ GSpec)

/-- Make two direct setup calls, with one adversary activation between them.
The last continuation can measure any of the caller's wires, including both
sets of answer wires when the two calls lend disjoint registers. -/
def around {n : ℕ} {In Out AdvQ AdvR W : Type} {LP : Fin n × In → Type}
    {LAdv : AdvQ → Type} {ιG : Type} {LG : ιG → Type} {GSpec : ιG → Type} {α : Type}
    (g₀ g₁ : ιG) (a : AdvQ) (e₀ : LG g₀ ↪ W) (ea : LAdv a ↪ W) (e₁ : LG g₁ ↪ W)
    (finish : GSpec g₀ → AdvR → GSpec g₁ →
      ProbOracleComp (EnvPorts n In Out AdvQ AdvR W LP LAdv LG GSpec) α) :
    ProbOracleComp (EnvPorts n In Out AdvQ AdvR W LP LAdv LG GSpec) α := do
  let r₀ ← ProbOracleComp.query (.inr ⟨.inr g₀, e₀⟩)
  let ack ← ProbOracleComp.query (.inr ⟨.inl (.inr a), ea⟩)
  let r₁ ← ProbOracleComp.query (.inr ⟨.inr g₁, e₁⟩)
  finish r₀ ack r₁

variable (G : QGlobalSetup LG GSpec)
variable (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
variable (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LAdv)
variable (C : Finset (Fin n))

/-- Expand the three activations in the stock host. The next setup evaluation
takes the setup state produced by the adversary activation. -/
theorem host_around {α : Type}
    (g₀ g₁ : ιG) (a : AdvQ) (e₀ : LG κ g₀ ↪ W) (ea : LAdv κ a ↪ W) (e₁ : LG κ g₁ ↪ W)
    (finish : GSpec g₀ → AdvR → GSpec g₁ →
      ProbOracleComp (EnvPorts n In Out AdvQ AdvR W (LP κ) (LAdv κ) (LG κ) GSpec) α)
    (s : (qgExecMachine G π A κ C).State) :
    ((qgExecMachine G π A κ C).host W).runFrom (around g₀ g₁ a e₀ ea e₁ finish) s =
      (do
        let (r₀, s₀) ← (((qgExecMachine G π A κ C).host W).handle
          (.inr ⟨.inr g₀, e₀⟩)).run s
        let (ack, s₁) ← (((qgExecMachine G π A κ C).host W).handle
          (.inr ⟨.inl (.inr a), ea⟩)).run s₀
        let (r₁, s₂) ← (((qgExecMachine G π A κ C).host W).handle
          (.inr ⟨.inr g₁, e₁⟩)).run s₁
        ((qgExecMachine G π A κ C).host W).runFrom (finish r₀ ack r₁) s₂) := by
  simp only [around, Machine.runFrom_bind, Machine.runFrom_query]

abbrev ClosedPorts (W : Type) := QPorts W (fun _ : Empty => Empty) OracleSpec.empty

/-- A closed query instruction with an explicit placement. -/
def evalOn {k : ℕ} (e : Fin k ↪ W) (U : Gate k) :
    ProbOracleComp (ClosedPorts W) Unit :=
  ProbOracleComp.query (spec := ClosedPorts W) (.inl ⟨k,e,.unitary U⟩)

/-- A direct global evaluation acts on the exact wires lent by the
environment. This specialization of the stock host lemma retains the setup
state and does not activate either the adversary or the protocol. -/
theorem host_public_gate {k : ℕ} (g : ιG) (e : LG κ g ↪ W) (f : Fin k ↪ LG κ g)
    (sA : (A κ C).State) (sP : (π κ C).State) (sG : (G κ).State) (v : GSpec g) (U : Gate k)
    (h : ((G κ).handle g).run sG =
      (do
        evalOn (f.trans Function.Embedding.inr) U
        pure (v, sG))) :
    ((((qgExecMachine G π A κ C).host W).handle (.inr ⟨.inr g,e⟩)).run ((sA, sP), sG)) =
      (do
        evalOn (f.trans (e.trans Function.Embedding.inl)) U
        pure (v, ((sA, sP), sG))) := by
  erw [qgExecMachine_host_setup G π A κ C g e ((sA, sP), sG)]
  rw [h]
  simp only [evalOn, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
    map_bind, map_pure]
  rw [ProbOracleComp.simulate_query, wireMap_inl]
  rfl

/-- Including a public-only caller in the full setup interface forwards exactly
the two evaluation calls and the one adversary activation, with the same wires. -/
theorem include_around {Public Control : Type}
    {PublicL : Public → Type} {ControlL : Control → Type}
    {PublicSpec : Public → Type} {ControlSpec : Control → Type}
    {α : Type} (g₀ g₁ : Public) (a : AdvQ) (e₀ : PublicL g₀ ↪ W)
    (ea : LAdv κ a ↪ W) (e₁ : PublicL g₁ ↪ W)
    (finish : PublicSpec g₀ → AdvR → PublicSpec g₁ →
      ProbOracleComp (EnvPorts n In Out AdvQ AdvR W (LP κ) (LAdv κ) PublicL PublicSpec) α) :
    ProbOracleComp.simulate
      (SetupPorts.includePublic (ControlL := ControlL) (ControlSpec := ControlSpec))
        (around g₀ g₁ a e₀ ea e₁ finish) =
      around (.inl g₀) (.inl g₁) a e₀ ea e₁ (fun v₀ ack v₁ =>
        ProbOracleComp.simulate SetupPorts.includePublic (finish v₀ ack v₁)) := by
  simp only [around, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
    SetupPorts.includePublic]
/-- Replace the three stock host calls by the two placed public gates and a
successful classical activation. The post-query continuation is still run by
that same host, with the actual post-activation state. -/
theorem host_around_gates {α : Type} {k₀ k₁ : ℕ}
    (g₀ g₁ : ιG) (a : AdvQ) (e₀ : LG κ g₀ ↪ W) (ea : LAdv κ a ↪ W) (e₁ : LG κ g₁ ↪ W)
    (f₀ : Fin k₀ ↪ LG κ g₀) (f₁ : Fin k₁ ↪ LG κ g₁)
    (sA tA : (A κ C).State) (sP tP : (π κ C).State) (sG tG : (G κ).State)
    (v₀ : GSpec g₀) (ack : AdvR) (v₁ : GSpec g₁) (U₀ : Gate k₀) (U₁ : Gate k₁)
    (finish : GSpec g₀ → AdvR → GSpec g₁ →
      ProbOracleComp (EnvPorts n In Out AdvQ AdvR W (LP κ) (LAdv κ) (LG κ) GSpec) α)
    (h₀ : ((G κ).handle g₀).run sG =
      (do
        evalOn (f₀.trans Function.Embedding.inr) U₀
        pure (v₀, sG)))
    (hwrite : ((((qgExecMachine G π A κ C).host W).handle
      (.inr ⟨.inl (.inr a),ea⟩)).run ((sA, sP), sG)) = pure (ack, ((tA, tP), tG)))
    (h₁ : ((G κ).handle g₁).run tG =
      (do
        evalOn (f₁.trans Function.Embedding.inr) U₁
        pure (v₁, tG))) :
    ((qgExecMachine G π A κ C).host W).runFrom (around g₀ g₁ a e₀ ea e₁ finish)
      ((sA, sP), sG) =
      (do
        evalOn (f₀.trans (e₀.trans Function.Embedding.inl)) U₀
        evalOn (f₁.trans (e₁.trans Function.Embedding.inl)) U₁
        ((qgExecMachine G π A κ C).host W).runFrom (finish v₀ ack v₁) ((tA, tP), tG)) := by
  erw [host_around G π A C g₀ g₁ a e₀ ea e₁ finish]
  rw [host_public_gate G π A C g₀ e₀ f₀ sA sP sG v₀ U₀ h₀, bind_assoc]
  apply bind_congr
  intro _
  simp only [pure_bind]
  erw [hwrite, pure_bind]
  erw [host_public_gate G π A C g₁ e₁ f₁ tA tP tG v₁ U₁ h₁, bind_assoc]

/-- Closing the device realizes the placed gate on the full joint density
matrix and gives the unit result deterministically. -/
theorem run_evalOn [Wires W] {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    {k : ℕ} (e : Fin k ↪ W) (U : Gate k)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    ProbOracleComp.runWith (closedHandler W) (evalOn e U) ρ =
      PMF.pure ((), ρ.evolve (place (e.trans Wires.equiv.toEmbedding) U)) := by
  unfold evalOn
  erw [ProbOracleComp.runWith_query]
  rfl
section Receiver

open EchoOT.BatchOTq Programmable SessionRouting
open FourPort (Layout)

variable {P : Params} {Sid : Type} {a b : ℕ} [DecidableEq Sid]

abbrev PublicPorts (P : Params) (a b : ℕ) (W : Type) :=
  EnvPorts 2 (BatchInput P) (OTOutput P.Output) Unit Bool W (EchoOT.BatchOTq.LP P)
    (fun _ => Empty) (PublicLend a b) PublicSpec

/-- Both coherent evaluations are direct public calls. The middle action is
a unit request to the simulator and has no control port, write credentials,
or packet supplied by this environment. -/
def observer [Wires W] (ρ : DeviceState (Wires.card W) Unit Unit)
    (e₀ e₁ : Fin (a+b) ↪ W) (finish : Bool → ProbOracleComp (PublicPorts P a b W) Bool) :
    QGlobalEnvironment 2 (BatchInput P) (OTOutput P.Output) Unit Bool
      (fun _ => PublicLend a b) PublicSpec (fun _ => EchoOT.BatchOTq.LP P) (fun _ _ => Empty) where
  Reg _ := W
  init _ _ := ρ
  prog _ _ := around .eval .eval () e₀ Function.Embedding.ofIsEmpty e₁ (fun _ ok _ => finish ok)

abbrev receiverCorrupt : Finset (Fin 2) := {1}

def written (st : State P Sid) (sid : Sid) (pkt : P.Packet) (digest : BitVec P.wb) :
    State P Sid :=
  (program (register st sid .receiver).2 sid (.receiver pkt digest)).2

theorem written_tables (T : Sid → FixedTables.Tables P) (sid : Sid)
    (pkt : P.Packet) (digest : BitVec P.wb) :
    (written { tables := T } sid pkt digest).tables =
      Function.update T sid ((Batch.receiver pkt digest).apply (T sid)) := by
  simp [written, register, program, Batch.role]

/-- For all superpositions, the new public gate uses the table family with
exactly one typed packet-digest cell updated. -/
theorem written_answer (L : Layout P Sid a b) (T : Sid → FixedTables.Tables P)
    (sid : Sid) (pkt : P.Packet) (digest : BitVec P.wb) :
    answer L (written { tables := T } sid pkt digest) =
      answer L { tables := Function.update T sid ((Batch.receiver pkt digest).apply (T sid)) } := by
  funext x
  simp [answer, written_tables]

abbrev JointWires (W : Type) := W ⊕ ((Empty ⊕ Empty) ⊕ Empty)

/-- Put each public XOR operator on the caller's lent wires in the closed
global execution register. -/
def placedPublic [Wires W] (e : Fin (a+b) ↪ W) (L : Layout P Sid a b) (st : State P Sid) :
    Gate (Wires.card (JointWires W)) :=
  place ((e.trans Function.Embedding.inl).trans Wires.equiv.toEmbedding) (xorGate (answer L st))

omit [DecidableEq Sid] in
/-- The two density-state gates can be extracted without measuring the
addresses or putting any independence restriction on their joint input. -/
theorem run_two_evals [Wires W] {Ref : Type} [Fintype Ref] [DecidableEq Ref] {α : Type}
    (e₀ e₁ : Fin (a+b) ↪ W) (L : Layout P Sid a b) (s₀ s₁ : State P Sid)
    (ρ : DeviceState (Wires.card (JointWires W)) Ref Unit)
    (finish : ProbOracleComp (ClosedPorts (JointWires W)) α) :
    ProbOracleComp.runWith (closedHandler (JointWires W))
      (do
        evalOn (e₀.trans Function.Embedding.inl) (xorGate (answer L s₀))
        evalOn (e₁.trans Function.Embedding.inl) (xorGate (answer L s₁))
        finish) ρ =
      ProbOracleComp.runWith (closedHandler (JointWires W)) finish
        ((ρ.evolve (placedPublic e₀ L s₀)).evolve (placedPublic e₁ L s₁)) := by
  simp only [ProbOracleComp.runWith_bind, run_evalOn, PMF.pure_bind, placedPublic]
abbrev receiverMachine (L : Layout P Sid a b) (sample : ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (pkt : P.Packet) (digest : BitVec P.wb) (κ : ℕ) :=
  qgExecMachine (fun _ => resource L sample) (ReceiverWrite.endpoint a b sid)
    (ReceiverWrite.fullSimulator a b pkt digest) κ receiverCorrupt

abbrev liftObserver [Wires W] (ρ : DeviceState (Wires.card W) Unit Unit)
    (e₀ e₁ : Fin (a+b) ↪ W) (finish : Bool → ProbOracleComp (PublicPorts P a b W) Bool) :=
  SetupPorts.liftEnvironment (ControlL := fun _ => ControlLend P Sid)
    (ControlSpec := ControlSpec P Sid) (observer ρ e₀ e₁ finish)

def liftFinish (finish : Bool → ProbOracleComp (PublicPorts P a b W) Bool) (ok : Bool) :
    ProbOracleComp (EnvPorts 2 (BatchInput P) (OTOutput P.Output) Unit Bool W
      (EchoOT.BatchOTq.LP P) (fun _ => Empty) (Lend P Sid a b) (Spec P Sid)) Bool :=
  ProbOracleComp.simulate SetupPorts.includePublic (finish ok)

private theorem receiver_init (L : Layout P Sid a b)
    (sample : ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (pkt : P.Packet) (digest : BitVec P.wb) (κ : ℕ) :
    (receiverMachine L sample sid pkt digest κ).init =
      (fun T => (((), ({} : BatchState P)), ({ tables := T } : State P Sid))) <$> sample := by
  erw [qgExecMachine_init]
  simp only [resource, ReceiverWrite.endpoint, ReceiverWrite.fullSimulator, ReceiverWrite.simulator,
    SetupPorts.liftAdversary, map_eq_pure_bind, bind_assoc, pure_bind]
  rfl

/-- The public-only observer's trace through the genuine global host. Both
native XOR instructions act on the wires from their own direct calls. -/
theorem host_receiver_observer [Wires W] (L : Layout P Sid a b)
    (sample : ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (pkt : P.Packet) (digest : BitVec P.wb) (κ : ℕ)
    (s : BatchState P) (T : Sid → FixedTables.Tables P)
    (ρ : DeviceState (Wires.card W) Unit Unit) (e₀ e₁ : Fin (a+b) ↪ W)
    (finish : Bool → ProbOracleComp (PublicPorts P a b W) Bool) (z : List Bool) :
    let M := receiverMachine L sample sid pkt digest κ
    (M.host W).runFrom (liftObserver (Sid := Sid) ρ e₀ e₁ finish κ z) (((),s),{ tables := T }) =
      (do
        evalOn (e₀.trans Function.Embedding.inl) (xorGate (answer L { tables := T }))
        evalOn (e₁.trans Function.Embedding.inl) (xorGate (answer L (written { tables := T } sid pkt digest)))
        (M.host W).runFrom (liftFinish (Sid := Sid) finish true)
          (((),s),written { tables := T } sid pkt digest)) := by
  dsimp only
  have obs : liftObserver (Sid := Sid) ρ e₀ e₁ finish κ z =
      around (Sum.inl Public.eval : Request P Sid) (.inl .eval) ()
        e₀ Function.Embedding.ofIsEmpty e₁
        (fun _ ok _ => liftFinish (Sid := Sid) finish ok) := by
    exact include_around (n := 2) (In := BatchInput P) (Out := OTOutput P.Output)
      (LP := fun _ => EchoOT.BatchOTq.LP P) (LAdv := fun _ _ => Empty) (κ := κ)
      (PublicL := PublicLend a b) (ControlL := ControlLend P Sid)
      (PublicSpec := PublicSpec) (ControlSpec := ControlSpec P Sid)
      Public.eval Public.eval () e₀ Function.Embedding.ofIsEmpty e₁ (fun _ ok _ => finish ok)
  rw [obs]
  exact host_around_gates (fun _ => resource L sample) (ReceiverWrite.endpoint a b sid)
    (ReceiverWrite.fullSimulator a b pkt digest) receiverCorrupt
    (.inl .eval) (.inl .eval) () e₀ Function.Embedding.ofIsEmpty e₁
    (Function.Embedding.refl _) (Function.Embedding.refl _)
    () () s s { tables := T } (written { tables := T } sid pkt digest) () true ()
    (xorGate (answer L { tables := T })) (xorGate (answer L (written { tables := T } sid pkt digest)))
    _
    rfl (ReceiverWrite.host_install L sample sid pkt digest κ Function.Embedding.ofIsEmpty s
      { tables := T } rfl rfl) rfl

/-- The continuation's observable after applying the exact pre-write and
post-write XOR operators to the caller's joint register. -/
def receiverObservation [Wires W] (L : Layout P Sid a b)
    (sample : ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (pkt : P.Packet) (digest : BitVec P.wb) (κ : ℕ)
    (ρ : DeviceState (Wires.card W) Unit Unit) (e₀ e₁ : Fin (a+b) ↪ W)
    (finish : Bool → ProbOracleComp (PublicPorts P a b W) Bool)
    (T : Sid → FixedTables.Tables P) : PMF Bool :=
  let M := receiverMachine L sample sid pkt digest κ
  let old : State P Sid := { tables := T }
  let patch : State P Sid :=
    { tables := Function.update T sid ((Batch.receiver pkt digest).apply (T sid)) }
  let ρ₀ : DeviceState (Wires.card (JointWires W)) Unit Unit :=
    zeroExtend ρ (Wires.card ((Empty ⊕ Empty) ⊕ Empty))
  let ρ₁ := (ρ₀.evolve (placedPublic e₀ L old)).evolve (placedPublic e₁ L patch)
  (ProbOracleComp.runWith (closedHandler (JointWires W))
    (Prod.fst <$> (M.host W).runFrom (liftFinish (Sid := Sid) finish true)
      (((), ({} : BatchState P)), written old sid pkt digest)) ρ₁).map Prod.fst

/-- Sample the shared tables once, evaluate the old public gate, install the
receiver's digest from the private simulator call, then evaluate the new
public gate. Any public continuation can observe the two query results by
measuring its retained wires. -/
theorem qgExec_receiver_observer [Wires W] (L : Layout P Sid a b)
    (sample : ProbComp (Sid → FixedTables.Tables P))
    (sid : Sid) (pkt : P.Packet) (digest : BitVec P.wb) (κ : ℕ)
    (ρ : DeviceState (Wires.card W) Unit Unit) (e₀ e₁ : Fin (a+b) ↪ W)
    (finish : Bool → ProbOracleComp (PublicPorts P a b W) Bool) (z : List Bool) :
    qgExec (fun _ => resource L sample) (ReceiverWrite.endpoint a b sid)
      (ReceiverWrite.fullSimulator a b pkt digest) receiverCorrupt
      (liftObserver (Sid := Sid) ρ e₀ e₁ finish) κ z =
      sample.eval.bind (receiverObservation L sample sid pkt digest κ ρ e₀ e₁ finish) := by
  refine (qgExec_of_init_map (fun _ => resource L sample) (ReceiverWrite.endpoint a b sid)
    (ReceiverWrite.fullSimulator a b pkt digest) receiverCorrupt
    (liftObserver (Sid := Sid) ρ e₀ e₁ finish) κ z sample
    (fun T => (((), ({} : BatchState P)), ({ tables := T } : State P Sid)))
    (receiver_init L sample sid pkt digest κ)).trans ?_
  apply congrArg (PMF.bind sample.eval)
  funext T
  change (ProbOracleComp.runWith (closedHandler (JointWires W))
    (Prod.fst <$> ((receiverMachine L sample sid pkt digest κ).host W).runFrom
      (liftObserver (Sid := Sid) ρ e₀ e₁ finish κ z) (((), ({} : BatchState P)), { tables := T }))
    (zeroExtend ρ (Wires.card ((Empty ⊕ Empty) ⊕ Empty)))).map Prod.fst = _
  rw [host_receiver_observer L sample sid pkt digest κ {} T ρ e₀ e₁ finish z]
  let next := written { tables := T } sid pkt digest
  let tail : ProbOracleComp (ClosedPorts (JointWires W))
      (Bool × (receiverMachine L sample sid pkt digest κ).State) :=
    ((receiverMachine L sample sid pkt digest κ).host W).runFrom
      (liftFinish (Sid := Sid) finish true) (((), ({} : BatchState P)), next)
  let ρ₀ : DeviceState (Wires.card (JointWires W)) Unit Unit :=
    zeroExtend ρ (Wires.card ((Empty ⊕ Empty) ⊕ Empty))
  let gates := do
    evalOn (e₀.trans Function.Embedding.inl) (xorGate (answer L { tables := T }))
    evalOn (e₁.trans Function.Embedding.inl) (xorGate (answer L next))
    tail
  change (ProbOracleComp.runWith (closedHandler (JointWires W)) (Prod.fst <$> gates) ρ₀).map
    Prod.fst = _
  have law := run_two_evals e₀ e₁ L { tables := T } next ρ₀ tail
  have canPatch : placedPublic e₁ L next =
      placedPublic e₁ L { tables := Function.update T sid ((Batch.receiver pkt digest).apply (T sid)) } := by
    unfold placedPublic next
    rw [written_answer]
  change ProbOracleComp.runWith (closedHandler (JointWires W)) gates ρ₀ = _ at law
  rw [canPatch] at law
  let patch : State P Sid :=
    { tables := Function.update T sid ((Batch.receiver pkt digest).apply (T sid)) }
  let ρ₁ := (ρ₀.evolve (placedPublic e₀ L { tables := T })).evolve (placedPublic e₁ L patch)
  change _ = (ProbOracleComp.runWith (closedHandler (JointWires W)) (Prod.fst <$> tail) ρ₁).map Prod.fst
  rw [ProbOracleComp.runWith_map (closedHandler (JointWires W)) Prod.fst gates ρ₀,
    ProbOracleComp.runWith_map (closedHandler (JointWires W)) Prod.fst tail ρ₁, law]
end Receiver
end EchoOT.BatchOT.Global.WriteExecution
