import QromOT.Security.FiatShamir.FSContinuation
import QromOT.Security.FiatShamir.FSFirstKeys
import QromOT.Security.Sender.SimS.Ideal

/-! # The four-round corrupt-sender simulator

The simulator implements the real routed ports using the ideal batch OT. It
uses the readiness flag at a response and supplies both effective messages at
payload delivery. Only the ideal functionality receives the honest choice. -/
noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum CorruptSender CorruptSender.Proofs
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.Sim (FLend FSpec FRep callF lift)
open QromOT.BatchOTq.Sender.SimS (FBS fStepS runFrom_callFS runFrom_sampleS recvReady)
open scoped Classical
variable {P : Params}

/-- A simulator exports exactly the four-round protocol's routed port. -/
abbrev Simulator (P : Params) (V : Type) :=
  QMachine V (FLend P) (FSpec P) (CutLend P)
    (netSpec (RoutedNetQ 2 (BatchInput P) (Query P))
      (RoutedNetR (OTOutput P.Output) (Option (Message P))))

namespace SenderSim

inductive Phase (P : Params)
  | start | checking (digest : BitVec P.wb) | waiting (messages : P.Flight6 → P.Pairs) | done

structure Private (P : Params) where
  T : P.Table
  G : P.BindTable
  H : Hashes P
  first : P.Flight1
  k : P.Row → ZMod 2 → P.KeyCoins
  phase : Phase P := .start
  fromSender : Option (Message P) := none
  fromReceiver : Option (Message P) := none

abbrev Answer (P : Params) := Option (P.Flight5 × (P.Flight6 → P.Pairs))

/-- Sample the correction and an effective-input decoder before seeing any payload. -/
def draw [Nonempty P.OutSeed] (cfg : SimConfig P) (s : Private P) (d : BitVec P.wb)
    (f : P.Flight4) : ProbComp (Answer P) := do
  let ab ← ProbComp.uniform P.OutSeed
  let b ← ProbComp.uniform (P.Row → ZMod 2)
  let V := s.T.viewAt f.1.1 (s.H.challenge (d,s.G f.1))
  if formatsOk f.1 && passes V s.k f b then
    let u ← ProbComp.uniform P.Choice
    return some ((ab,u),decodedPairs cfg s.T V s.k f ab b u)
  else return none

/-- The observer's projection selects a branch after the simulator has fixed both inputs. -/
def project (σ : P.Choice) : Answer P → Decision P
  | none => (none, fun _ => none)
  | some (reply,messages) => (some reply, fun Y => some (select (messages Y) σ))

theorem draw_law [Nonempty P.OutSeed] (cfg : SimConfig P) (s : Private P) (d : BitVec P.wb)
    (f : P.Flight4) (σ : P.Choice) :
    let V := s.T.viewAt f.1.1 (s.H.challenge (d,s.G f.1))
    ((draw cfg s d f).eval.map (project σ)) = (Cslib.Probability.PMF.uniformOfFintype P.OutSeed).bind
      fun ab => (Cslib.Probability.PMF.uniformOfFintype (P.Row → ZMod 2)).bind
        (simDecision cfg s.T V s.k f ab σ) := by
  dsimp only
  simp only [draw,ProbComp.eval_bind,ProbComp.eval_uniform,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext ab
  apply congrArg (PMF.bind _)
  funext b
  unfold simDecision
  split
  · simp only [ProbComp.eval_bind,ProbComp.eval_uniform,ProbComp.eval_pure,PMF.map_bind,PMF.pure_map]
    rw [← PMF.bind_pure_comp]
    rfl
  · simp [project]

def record (s : Private P) : Answer P → Option (Message P) × Private P
  | none => (none, {s with phase := .done})
  | some (v,messages) =>
    let o := some (Message.correction v)
    (o,{s with phase := .waiting messages, fromReceiver := o})

def recv [Nonempty P.OutSeed] {V : Type} (cfg : SimConfig P) (s : Private P)
    (m : Message P) : ProbOracleComp (QPorts V (FLend P) (FSpec P)) (Option (Message P) × Private P) := do
  match s.phase,m with
  | .checking d, .response f =>
    let status ← callF (.inr .query)
    if recvReady status then
      let a ← ProbOracleComp.sample (draw cfg s d f)
      if a.isNone then
        let _ ← callF (.inr .abort)
        return record s a
      else return record s a
    else return (none,s)
  | .waiting messages, .payload Y =>
    let _ ← callF (.inl (0,.send (messages Y)))
    let _ ← callF (.inr .deliver)
    return (none,{s with phase := .done})
  | _,_ => return (none,s)

def keyReply (s : Private P) : Option (Message P) × Private P :=
  let o := some (Message.keys s.first)
  (o,{s with phase := .checking (s.H.first s.first), fromReceiver := o})

private def queryGate {n m : ℕ} (f : (Fin n → Bool) → Fin m → Bool) (s : Private P) :
    ProbOracleComp (QPorts (Empty ⊕ Fin (n+m)) (FLend P) (FSpec P))
      (RoutedNetR (OTOutput P.Output) (Option (Message P)) × Private P) := do
  let _ ← ProbOracleComp.query (.inl ⟨n+m,Function.Embedding.inr,.unitary (xorGate f)⟩)
  return (.inr none,s)

def net [Nonempty P.OutSeed] (cfg : SimConfig P) : (q : Query P) → Private P →
    ProbOracleComp (QPorts (Empty ⊕ lend P q) (FLend P) (FSpec P))
      (RoutedNetR (OTOutput P.Output) (Option (Message P)) × Private P)
  | .deliver i,s =>
    if i = 1 then match s.phase,s.fromSender with
      | .start,_ => pure (Prod.map .inr id (keyReply s))
      | _,some m => Prod.map .inr id <$> recv cfg s m
      | _,none => pure (.inr none,s)
    else pure (.inr none,s)
  | .inject i m,s =>
    if i = 0 then Prod.map .inr id <$> recv cfg {s with fromSender := some m} m
    else pure (.inr none,s)
  | .read i,s => pure (.inr (if i = 0 then s.fromSender else s.fromReceiver),s)
  | .main,s => queryGate (mainFun P s.T) s
  | .bind,s => queryGate (bindFun P s.G) s
  | .first,s => queryGate (onBits (fun K => bitVecEquiv P.wb (s.H.first K))) s
  | .challenge,s => queryGate (onBits (fun a : Digests P => code P.Seed (s.H.challenge a))) s

/-- The coherent main oracle used by the simulator and the switched-key receiver. -/
def programmed (n : FirstNonce P) (k : P.Row × ZMod 2 → P.KeyCoins) (T : P.Table) : P.Table :=
  programFirst T (firstFlight n) (firstPads n) (fun i a => P.pubKey (T.setup i) (k (i,a)))

/-- Adaptive first-check bound on the actual programmed reference table. -/
theorem referenceProgrammed (n : FirstNonce reference) (k : reference.Row × ZMod 2 → reference.KeyCoins) :
    FirstCheckWithRank reference (fun _ _ _ => Function.curry k) (1/2^41) (programmed n k) :=
  addPrivateRank (program := programmed n k) _ (by positivity) referenceRank
    (referenceFirstCheck (fun _ _ _ => Function.curry k) (programmed n k))

/-- Adaptive first-check bound on the actual programmed compact table. -/
theorem compactProgrammed (n : FirstNonce compact) (k : compact.Row × ZMod 2 → compact.KeyCoins) :
    FirstCheckWithRank compact (fun _ _ _ => Function.curry k) (1/2^41) (programmed n k) :=
  addPrivateRank (program := programmed n k) _ (by positivity) compactRank
    (compactFirstCheck (fun _ _ _ => Function.curry k) (programmed n k))

def init [Nonempty P.Table] [Nonempty P.Seed] (keyS : ProbComp P.KeyCoins) : ProbComp (Private P) := do
  let G ← ProbComp.uniform P.BindTable
  let first ← ProbComp.uniform (P.Flight1 → BitVec P.wb)
  let challenge ← ProbComp.uniform (Digests P → P.Seed)
  let T ← ProbComp.uniform P.Table
  let n ← ProbComp.uniform (FirstNonce P)
  let k ← samplePi (ι := P.Row × ZMod 2) keyS
  return { T := programmed n k T, G, H := ⟨first,challenge⟩,
           first := firstFlight n, k := Function.curry k }

def machine [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) : Simulator P Empty where
  State := Private P
  init := init keyS
  handle
    | .inl _ => fun s => pure (.inl none,s)
    | .inr q => fun s => net cfg q s


section Ideal
variable [Nonempty P.OutSeed]

/-- A single classical receive transition, evaluated with the actual ideal OT
state. This retains both states even on a stalled or malformed response. -/
def evalRecv (cfg : SimConfig P) (s : Private P) (F : BatchState P) (m : Message P) :
    ProbComp ((Option (Message P) × Private P) × BatchState P) := do
  match s.phase,m with
  | .checking d,.response f =>
    if F.receiverChoice.isSome then
      let a ← draw cfg s d f
      return (record s a, if a.isNone then (backdoorStep .abort F).2 else F)
    else return ((none,s),F)
  | .waiting messages,.payload Y =>
    return ((none,{s with phase := .done}), (backdoorStep .deliver
      (inputStep 0 (.send (messages Y)) F).2).2)
  | _,_ => return ((none,s),F)

/-- Exact native execution against the corruption-routed ideal batch functionality. -/
theorem recv_ideal (κ : ℕ) {L V : Type} (embed : (Empty ⊕ Empty) ⊕ L ↪ V)
    (cfg : SimConfig P) (s : Private P) (F : BatchState P) (m : Message P) :
    (FBS κ embed).runFrom (lift (recv (V := Empty ⊕ L) cfg s m)) F =
      ProbOracleComp.sample (evalRecv cfg s F m) := by
  rcases s with ⟨T,G,H,K,k,phase,sent,reply⟩
  cases phase with
  | start | done => cases m <;> rfl
  | checking d =>
    cases m with
    | response f =>
      simp only [recv,evalRecv]
      rw [runFrom_callFS]
      change (FBS κ embed).runFrom (lift (if F.receiverChoice.isSome then _ else _)) F = _
      cases h : F.receiverChoice.isSome with
      | false => rfl
      | true =>
        simp only [ite_true,ProbOracleComp.sample_bind,ProbOracleComp.sample_pure]
        rw [runFrom_sampleS]
        apply bind_congr
        rintro (_ | a)
        · simp only [Option.isNone_none,ite_true]
          rw [runFrom_callFS]
          rfl
        · rfl
    | _ => rfl
  | waiting messages =>
    cases m with
    | payload y =>
      simp only [recv,evalRecv]
      rw [runFrom_callFS,runFrom_callFS]
      rfl
    | _ => rfl

private theorem recv_routed (κ : ℕ) {L V : Type} (embed : (Empty ⊕ Empty) ⊕ L ↪ V)
    (cfg : SimConfig P) (s : Private P) (F : BatchState P) (m : Message P) :
    (FBS κ embed).runFrom (lift (Prod.map (Sum.inr (α := Option (OTOutput P.Output))) id <$>
        recv (V := Empty ⊕ L) cfg s m)) F =
      ProbOracleComp.sample (Prod.map (Prod.map .inr id) id <$> evalRecv cfg s F m) := by
  refine (congrArg (fun X => (FBS κ embed).runFrom X F) (ProbOracleComp.simulate_map _ _ _)).trans ?_
  refine (Machine.runFrom_map _ _ _ _).trans ?_
  rw [recv_ideal,ProbOracleComp.sample_map]
  rfl

variable [Nonempty P.Table] [Nonempty P.Seed]
open QromOT.BatchOTq.Sender.SimS (FqS)

/-- The closed ideal execution with the four-round simulator on its routed network port. -/
def idealMachine (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ) :=
  ((machine keyS cfg).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
    ((FqS P κ).routeCorrupt {0})

theorem ideal_party (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    (i : Fin 2) (x : BatchInput P) (s : Private P) (F : BatchState P) :
    ((idealMachine keyS cfg κ).handle (.inl (i,x))).run (s,F) =
      pure (if i = 0 then none else (inputStep i x F).1,
        (s, if i = 0 then F else (inputStep i x F).2)) := by
  rcases fin_two_cases i with rfl | rfl <;> rfl

theorem ideal_net (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    (q : Query P) (s : Private P) (F : BatchState P) :
    ((idealMachine keyS cfg κ).handle (.inr (.inr q))).run (s,F) =
      Equiv.prodAssoc _ _ _ <$>
        (FBS κ (Function.Embedding.refl _)).runFrom (lift (net cfg q s)) F :=
  QMachine.comp_handle_run_below _ _ _ _

theorem ideal_inject (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    (s : Private P) (F : BatchState P) (m : Message P) :
    ((idealMachine keyS cfg κ).handle (.inr (.inr (.inject 0 m)))).run (s,F) =
      Equiv.prodAssoc _ _ _ <$> ProbOracleComp.sample
        (Prod.map (Prod.map .inr id) id <$> evalRecv cfg {s with fromSender := some m} F m) := by
  rw [ideal_net]
  exact congrArg _ (recv_routed κ _ cfg _ F m)


theorem ideal_deliver (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    (s : Private P) (F : BatchState P) :
    ((idealMachine keyS cfg κ).handle (.inr (.inr (.deliver 1)))).run (s,F) =
      Equiv.prodAssoc _ _ _ <$> ProbOracleComp.sample
        (match s.phase,s.fromSender with
         | .start,_ => pure (Prod.map .inr id (keyReply s),F)
         | _,some m => Prod.map (Prod.map .inr id) id <$> evalRecv cfg s F m
         | _,none => pure ((.inr none,s),F)) := by
  rw [ideal_net]
  apply congrArg
  rcases s with ⟨T,G,H,K,k,ph,out,reply⟩
  cases ph <;> cases out <;> first | rfl | exact recv_routed κ _ cfg _ F _

omit [Nonempty P.OutSeed] [Nonempty P.Table] [Nonempty P.Seed] in
/-- The caller's poll returns the selected effective input once the simulator
has submitted both branches to the ideal OT and released delivery. -/
theorem payload_poll (messages : P.Flight6 → P.Pairs) (Y : P.Flight6) (σ : P.Choice)
    (F : BatchState P) (ready : F.receiverChoice = some σ) (fresh : F.senderMsgs = none)
    (ok : F.aborted = false) :
    (inputStep 1 .query (backdoorStep .deliver (inputStep 0 (.send (messages Y)) F).2).2).1 =
      some (.delivered (select (messages Y) σ)) := by
  simp [inputStep,backdoorStep,BatchState.receiverOutput,ready,fresh,ok]

abbrev RealAdv (P : Params) (Q R : Type) (L : ℕ → Q → Type) :=
  QExecAdversary 2 (BatchInput P) (OTOutput P.Output) (Query P) (Option (Message P)) Q R
    (fun _ => LP P) (fun _ => lend P) L

def adversary {Q R : Type} {L : ℕ → Q → Type} (A : RealAdv P Q R L)
    (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) : QromOT.BatchOTq.IdealAdv P Q R L where
  Reg κ := A.Reg κ ⊕ Empty
  machine κ C := (A κ C).comp (machine keyS cfg)

/-- Actual CSLib ideal execution, regrouped with the real adversary in front of
the closed simulator/ideal-OT machine. Applies to every native environment. -/
theorem execution {Q R : Type} {L : ℕ → Q → Type} (A : RealAdv P Q R L)
    (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) (κ : ℕ)
    {W Ref β : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (Z : ProbOracleComp (QPorts W (Sum.elim (LP P) (L κ))
      (execSpec 2 (BatchInput P) (OTOutput P.Output) Q R)) β)
    (ρ : DeviceState (Wires.card W) Ref Unit) :
    (qExecMachine ((fbatchOT P).toQ (LP := fun _ => LP P) (LB := fun _ _ => Empty)).toQProtocol
        (adversary A keyS cfg) κ {0}).run Z ρ =
      (((A κ {0}).liftRight (LP P) (partySpec 2 (BatchInput P) (OTOutput P.Output))).comp
        (idealMachine keyS cfg κ)).run Z ρ := by
  simp only [qExecMachine,adversary]
  rw [QMachine.liftRight_comp]
  exact QMachine.run_comp_assoc _ _ _ Z ρ

end Ideal

section Budget

open OracleComp (IsQueryBounded IsCostBounded)

theorem draw_bounded [Nonempty P.OutSeed] (cfg : SimConfig P) (s : Private P) (d : BitVec P.wb)
    (f : P.Flight4) : IsQueryBounded (draw cfg s d f) 3 := by
  refine (uniform_isQueryBounded _).bind (m := 2) fun ab => ?_
  refine (uniform_isQueryBounded _).bind (m := 1) fun b => ?_
  dsimp only
  split
  · exact ((uniform_isQueryBounded _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega)
  · exact .pure _ _

theorem recv_bounded [Nonempty P.OutSeed] {V : Type} (cfg : SimConfig P) (s : Private P)
    (m : Message P) : IsQueryBounded (recv (V := V) cfg s m) 5 := by
  unfold recv
  split
  · refine (IsCostBounded.query _).bind (m := 4) fun status => ?_
    split
    · refine (isQueryBounded_sample (draw_bounded _ _ _ _)).bind (m := 1) fun a => ?_
      split
      · exact ((IsCostBounded.query _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega)
      · exact .pure _ _
    · exact .pure _ _
  · exact ((IsCostBounded.query _).bind (m := 1) fun _ =>
      ((IsCostBounded.query _).bind fun _ => IsCostBounded.pure _ 0).mono (by omega)).mono (by omega)
  · exact .pure _ _

theorem net_bounded [Nonempty P.OutSeed] (cfg : SimConfig P) (q : Query P) (s : Private P) :
    IsQueryBounded (net cfg q s) 5 := by
  cases q with
  | deliver i =>
    simp only [net]
    split
    · split
      · exact .pure _ _
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (recv_bounded _ _ _)
      · exact .pure _ _
    · exact .pure _ _
  | inject i m =>
    simp only [net]
    split
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (recv_bounded _ _ _)
    · exact .pure _ _
  | read i => exact .pure _ _
  | main | bind | first | challenge =>
    exact ((IsCostBounded.query _).bind (m := 0) fun _ => .pure _ _).mono (by omega)

/-- Calls count native samples and gates, with the same convention as CSLib's
six-round reduction. Local computation is accounted for separately. -/
theorem bounded [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    (keyS : ProbComp P.KeyCoins) (cfg : SimConfig P) {c : ℕ} (h : IsQueryBounded keyS c) :
    (machine keyS cfg).IsBounded (Fintype.card (P.Row × ZMod 2) * c + 5) := by
  have u := uniform_isQueryBounded
  have hk := samplePi_isQueryBounded (ι := P.Row × ZMod 2) h
  refine ⟨((u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ => (u _).bind fun _ =>
    (u _).bind fun _ => hk.bind fun _ => IsCostBounded.pure _ 0).mono (by omega),?_⟩
  rintro (x | q) s
  · exact .pure _ _
  · exact (net_bounded cfg q s).mono (by omega)

end Budget


end SenderSim
end QromOT.BatchOT.FS
