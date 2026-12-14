import QromOT.Security.FiatShamir.Sender.Simulator

/-! # The native receiver after the FS check

After the check there is only one live input: a payload. Every other activation
can still inspect mailboxes, poll, or call the same four coherent oracles. -/
noncomputable section
namespace QromOT.BatchOT.FS
open QromOT.BatchOTq Cslib Cslib.Quantum
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
variable {P : Params}

namespace Tail

structure Cursor (P : Params) where
  inbox : Option (Message P)
  result : Option (OTOutput P.Output)

def deliver (decode : P.Flight6 → Option P.Output) (s : Cursor P) : Cursor P :=
  match s.result,s.inbox with
  | none,some (.payload Y) => {s with result := (decode Y).map OTOutput.delivered}
  | _,_ => s

def oracleGate {S : Type} {n m : ℕ} (f : (Fin n → Bool) → Fin m → Bool) (s : S) :
    ProbOracleComp (QPorts (Empty ⊕ Fin (n+m)) (fun _ : Empty => Empty) OracleSpec.empty)
      (Option (Message P) × S) := do
  let _ ← ProbOracleComp.query (.inl ⟨n+m,Function.Embedding.inr,.unitary (xorGate f)⟩)
  return (none,s)

def net (T : P.Table) (G : P.BindTable) (H : Hashes P) (reply : Option (Message P))
    (decode : P.Flight6 → Option P.Output) : (q : Query P) → Cursor P →
    ProbOracleComp (QPorts (Empty ⊕ lend P q) (fun _ : Empty => Empty) OracleSpec.empty)
      (Option (Message P) × Cursor P)
  | .deliver i,s => pure (none,if i = 1 then deliver decode s else s)
  | .inject i m,s => pure (none,if i = 0 then deliver decode {s with inbox := some m} else s)
  | .read i,s => pure (if i = 0 then s.inbox else reply,s)
  | .main,s => oracleGate (mainFun P T) s
  | .bind,s => oracleGate (bindFun P G) s
  | .first,s => oracleGate (onBits (fun K => bitVecEquiv P.wb (H.first K))) s
  | .challenge,s => oracleGate (onBits (fun a : Digests P => code P.Seed (H.challenge a))) s

/-- After a check, the public correction and a payload decoder determine the
rest of the execution given the same four oracle tables. -/
def machine (T : P.Table) (G : P.BindTable) (H : Hashes P) (reply : Option (Message P))
    (fallback : Option (OTOutput P.Output)) (decode : P.Flight6 → Option P.Output) (initial : Cursor P) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (CutLend P) (CutReply P) where
  State := Cursor P
  init := pure initial
  handle
    | .inl (i,x) => fun s => pure (match i,x with | 1,.query => s.result.orElse (fun _ => fallback) | _,_ => none,s)
    | .inr q => net T G H reply decode q

/-- Native receiver state represented by the final result, or by retained
labels while the receiver is still waiting for a payload. -/
def embed (st : State P) (σ : P.Choice) (lab : Option (P.Row → P.L)) (reply : Option (Message P))
    (s : Cursor P) : State P :=
  {st with
    choice := some σ
    fromSender := s.inbox
    fromReceiver := reply
    receiver := match s.result with | some o => .done o | none => lab.elim (.done .aborted) ReceiverPhase.waiting}

def decodeLabels (st : State P) (σ : P.Choice) (lab : Option (P.Row → P.L)) (Y : P.Flight6) :=
  Receiver.output st.T st.r σ lab (some Y)

def fallback (lab : Option (P.Row → P.L)) : Option (OTOutput P.Output) :=
  if lab.isNone then some .aborted else none

private theorem embed_step (st : State P) (σ : P.Choice) (lab : Option (P.Row → P.L))
    (reply : Option (Message P)) (s : Cursor P) (start : Bool) :
    receiverStep start (embed st σ lab reply s) =
      (none,embed st σ lab reply (deliver (decodeLabels st σ lab) s)) := by
  rcases s with ⟨m,o⟩
  cases lab <;> cases o <;> cases m <;> first | rfl | (cases ‹Message P› <;> rfl)

section Native
variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

private theorem embed_handle (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (st : State P) (σ : P.Choice) (lab : Option (P.Row → P.L)) (reply : Option (Message P))
    (s₀ s : Cursor P) (p : CutPort P) :
    ((protocol P encS keyS κ {0}).handle p).run (embed st σ lab reply s) =
      Prod.map id (embed st σ lab reply) <$>
        ((machine st.T st.bind st.H reply (fallback lab) (decodeLabels st σ lab) s₀).handle p).run s := by
  rcases p with ⟨i,x⟩ | q
  · fin_cases i <;> cases x <;> rcases s with ⟨m,o⟩ <;> cases lab <;> cases o <;> rfl
  cases q with
  | deliver i =>
    fin_cases i
    · rfl
    · exact congrArg pure (embed_step st σ lab reply s true)
  | inject i m =>
    fin_cases i
    · exact congrArg pure (embed_step st σ lab reply {s with inbox := some m} false)
    · rfl
  | read i => fin_cases i <;> rfl
  | main | bind | first | challenge =>
    rfl

/-- Equality of complete native post-check programs, for every subsequent
caller, including calls to each quantum oracle on entangled wires. -/
theorem native (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    {W α : Type} (st : State P) (σ : P.Choice) (lab : Option (P.Row → P.L)) (reply : Option (Message P))
    (s : Cursor P) (Z : ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α) :
    ((protocol P encS keyS κ {0}).host W).runFrom Z (embed st σ lab reply s) =
      Prod.map id (embed st σ lab reply) <$>
        ((machine st.T st.bind st.H reply (fallback lab) (decodeLabels st σ lab) s).host W).runFrom Z s := by
  refine Machine.runFrom_map_state ((protocol P encS keyS κ {0}).host W)
    ((machine st.T st.bind st.H reply (fallback lab) (decodeLabels st σ lab) s).host W) (embed st σ lab reply) ?_ Z s
  intro port t
  rcases port with op | ⟨p,l⟩
  · erw [QMachine.host_handle_inl,QMachine.host_handle_inl,Functor.map_map]
    rfl
  · erw [QMachine.host_handle_inr,QMachine.host_handle_inr,embed_handle,ProbOracleComp.simulate_map]
    rfl

def responseDecision (st : State P) (d : BitVec P.wb) (f : P.Flight4) (σ : P.Choice) : Decision P :=
  let lab := check st.T st.H st.bind st.r d f
  (Receiver.flight5 st.r σ lab,fun Y => Receiver.output st.T st.r σ lab (some Y))

/-- Resume the caller from the check's actual reply. Rejection leaves any
previous outgoing packet readable and makes subsequent polls return abort. -/
def afterCheck {W α : Type} (T : P.Table) (G : P.BindTable) (H : Hashes P)
    (old : Option (Message P)) (f : P.Flight4) (a : Decision P)
    (next : Option (Message P) → ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α) :
    ProbOracleComp (ClosedPorts (W ⊕ Empty)) α :=
  let msg := a.1.map Message.correction
  let c : Cursor P := ⟨some (.response f),none⟩
  let M := machine T G H (msg.orElse fun _ => old)
    (if a.1.isNone then some .aborted else none) a.2 c
  Prod.fst <$> (M.host W).runFrom (next msg) c

/-- The complete honest receiver continuation from an eligible check depends
only on its decision, its prior outgoing packet, and the fixed oracle tables.
This includes both rejection and every possible future payload and schedule. -/
theorem checked {W α : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (st : State P) (d : BitVec P.wb) (f : P.Flight4) (σ : P.Choice) (start : Bool)
    (next : Option (Message P) → ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α) :
    let pre := {st with receiver := .checking d, fromSender := some (.response f), choice := some σ}
    let step := receiverStep start pre
    Prod.fst <$> ((protocol P encS keyS κ {0}).host W).runFrom (next step.1) step.2 =
      afterCheck st.T st.bind st.H st.fromReceiver f (responseDecision st d f σ) next := by
  let lab := check st.T st.H st.bind st.r d f
  let msg := (Receiver.flight5 st.r σ lab).map Message.correction
  let c : Cursor P := ⟨some (.response f),none⟩
  let reply := msg.orElse fun _ => st.fromReceiver
  intro pre step
  have he : step = (msg,embed st σ lab reply c) := by
    dsimp only [step,pre,receiverStep]
    change (match check st.T st.H st.bind st.r d f with | none => _ | some _ => _) = _
    cases h : check st.T st.H st.bind st.r d f <;> simp only [msg,lab,reply,h] <;> rfl
  rw [he]
  change (Prod.fst <$> ((protocol P encS keyS κ {0}).host W).runFrom (next msg) (embed st σ lab reply c)) = _
  rw [native]
  erw [Functor.map_map]
  have hfb : (if (Receiver.flight5 st.r σ lab).isNone then some (OTOutput.aborted : OTOutput P.Output) else none) = fallback lab := by
    cases lab <;> rfl
  unfold afterCheck responseDecision
  dsimp only
  change _ = Prod.fst <$> ((machine st.T st.bind st.H reply
    (if (Receiver.flight5 st.r σ lab).isNone then some .aborted else none)
    (decodeLabels st σ lab) c).host W).runFrom (next msg) c
  rw [hfb]
  rfl

omit [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
    [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
/-- Once the first message has been sent, the receiver's nonce pads and its
initial check seed disappear from its decision. The challenge still comes
from the two actual FS hash tables at the submitted packet. -/
theorem nonceDecision (st : State P) (d : BitVec P.wb) (f : P.Flight4) (σ : P.Choice)
    (n : FirstNonce P) (k : P.Row → ZMod 2 → P.KeyCoins) (b : P.Row → ZMod 2)
    (ab : P.OutSeed) (unused : P.Seed) :
    responseDecision {st with r := nonceCoins b (fun i => k i (b i)) n unused ab} d f σ =
      honestDecision st.T st.H st.bind d k f ab σ b := rfl

/-- Native real-versus-simulated correction and payload continuation at an
eligible response, with the exact switched-key nonce coins. The caller keeps
its current quantum/reference state; after the reply it may adaptively poll,
replace a payload, query an oracle, or stop. -/
theorem checkedGap {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (cfg : CorruptSender.SimConfig P) (rows : ∀ i, i ∈ cfg.rows) (solve : cfg.solve.Correct)
    (st : State P) (d : BitVec P.wb) (f : P.Flight4) (σ : P.Choice) (start : Bool)
    (n : FirstNonce P) (keys : P.Packet → P.Row → ZMod 2 → P.KeyCoins) (unused : P.Seed)
    (next : Option (Message P) → ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (ψ : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) :
    let obs := fun (prog : ProbOracleComp (ClosedPorts (W ⊕ Empty)) Bool) =>
      (ProbOracleComp.runWith (closedHandler (W ⊕ Empty)) prog ψ).map Prod.fst
    let k := keys f.1
    let real := (Cslib.Probability.PMF.uniformOfFintype P.OutSeed).bind fun ab =>
      (Cslib.Probability.PMF.uniformOfFintype (P.Row → ZMod 2)).bind fun b =>
        let pre := {st with
          r := nonceCoins b (fun i => k i (b i)) n unused ab
          receiver := .checking d
          fromSender := some (.response f)
          choice := some σ}
        let step := receiverStep start pre
        obs (Prod.fst <$> ((protocol P encS keyS κ {0}).host W).runFrom (next step.1) step.2)
    let V := st.T.viewAt f.1.1 (st.H.challenge (d,st.bind f.1))
    let sim := (Cslib.Probability.PMF.uniformOfFintype P.OutSeed).bind fun ab =>
      ((Cslib.Probability.PMF.uniformOfFintype (P.Row → ZMod 2)).bind
        (simDecision cfg st.T V k f ab σ)).bind fun a =>
          obs (afterCheck st.T st.bind st.H st.fromReceiver f a next)
    |(real true).toReal - (sim true).toReal| ≤ fullScore st.T keys (fun L => st.H.challenge (d,st.bind L)) (some f) := by
  intro obs k real V sim
  let test (a : Decision P) := obs (afterCheck st.T st.bind st.H st.fromReceiver f a next)
  have hre : real = (Cslib.Probability.PMF.uniformOfFintype P.OutSeed).bind fun ab =>
      ((Cslib.Probability.PMF.uniformOfFintype (P.Row → ZMod 2)).map
        (honestDecision st.T st.H st.bind d k f ab σ)).bind test := by
    apply congrArg (PMF.bind _)
    funext ab
    rw [PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext b
    let base := {st with r := nonceCoins b (fun i => k i (b i)) n unused ab}
    exact congrArg obs (checked encS keyS κ base d f σ start next)
  rw [hre]
  exact decisionGap cfg rows solve st.T st.H st.bind d keys f σ test

/-- The same bound with the native simulator's actual private sampler. -/
theorem checkedSimulatorGap {W Ref : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (cfg : CorruptSender.SimConfig P) (rows : ∀ i, i ∈ cfg.rows) (solve : cfg.solve.Correct)
    (st : State P) (d : BitVec P.wb) (f : P.Flight4) (σ : P.Choice) (start : Bool)
    (n : FirstNonce P) (s : SenderSim.Private P) (hT : s.T = st.T) (hG : s.G = st.bind)
    (hH : s.H = st.H) (unused : P.Seed)
    (next : Option (Message P) → ProbOracleComp (QPorts W (CutLend P) (CutReply P)) Bool)
    (ψ : DeviceState (Wires.card (W ⊕ Empty)) Ref Unit) :
    let obs := fun (prog : ProbOracleComp (ClosedPorts (W ⊕ Empty)) Bool) =>
      (ProbOracleComp.runWith (closedHandler (W ⊕ Empty)) prog ψ).map Prod.fst
    let k := s.k
    let real := (Cslib.Probability.PMF.uniformOfFintype P.OutSeed).bind fun ab =>
      (Cslib.Probability.PMF.uniformOfFintype (P.Row → ZMod 2)).bind fun b =>
        let pre := {st with
          r := nonceCoins b (fun i => k i (b i)) n unused ab
          receiver := .checking d
          fromSender := some (.response f)
          choice := some σ}
        let step := receiverStep start pre
        obs (Prod.fst <$> ((protocol P encS keyS κ {0}).host W).runFrom (next step.1) step.2)
    let sim := (SenderSim.draw cfg s d f).eval.bind fun a =>
      obs (afterCheck st.T st.bind st.H st.fromReceiver f (SenderSim.project σ a) next)
    |(real true).toReal - (sim true).toReal| ≤
      fullScore st.T (fun _ => s.k) (fun L => st.H.challenge (d,st.bind L)) (some f) := by
  intro obs k real sim
  let test (a : Decision P) := obs (afterCheck st.T st.bind st.H st.fromReceiver f a next)
  have law := congrArg (fun μ : PMF (Decision P) => μ.bind test)
    (SenderSim.draw_law cfg s d f σ)
  rw [PMF.bind_map,PMF.bind_bind,hT,hG,hH] at law
  change |(real true).toReal - (((SenderSim.draw cfg s d f).eval.bind (test ∘ SenderSim.project σ)) true).toReal| ≤ _
  rw [law]
  exact checkedGap encS keyS κ cfg rows solve st d f σ start n (fun _ => s.k) unused next ψ

/-- An eligible host activation is either delivery of the saved response or a
corrupt injection of that response. Both routes enter the same receiver check. -/
theorem pendingCheck {W α : Type} (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (κ : ℕ) (st : State P) (q : Query P) (borrow : lend P q ↪ W)
    (d : BitVec P.wb) (f : P.Flight4) (hit : checkAtCall st q = some (d,f))
    (next : Option (Message P) → ProbOracleComp (QPorts W (CutLend P) (CutReply P)) α) :
    ∃ σ, st.choice = some σ ∧
      (Prod.fst <$> ((protocol P encS keyS κ {0}).host W).runFrom
        (.liftBind (.inr (.inr ⟨.inr q,borrow⟩)) next) st) =
        afterCheck st.T st.bind st.H st.fromReceiver f (responseDecision st d f σ) next := by
  let M := (protocol P encS keyS κ {0}).host W
  have run (i : Query P) (l : lend P i ↪ W) (a : State P) (out : Step P)
      (act : ((protocol P encS keyS κ {0}).handle (.inr i)).run a = pure out) :
      M.runFrom (.liftBind (.inr (.inr ⟨.inr i,l⟩)) next) a =
        M.runFrom (next out.1) out.2 := by
    change (((protocol P encS keyS κ {0}).host W).handle (.inr ⟨.inr i,l⟩)).run a >>= _ = _
    erw [QMachine.host_handle_inr,act,ProbOracleComp.simulate_pure,pure_bind]
    cases out
    rfl
  have go (a : State P) (h : eligibleCheck a = some (d,f)) (start : Bool) :
      ∃ σ, a.choice = some σ ∧
        (Prod.fst <$> M.runFrom (next (receiverStep start a).1) (receiverStep start a).2) =
          afterCheck a.T a.bind a.H a.fromReceiver f (responseDecision a d f σ) next := by
    rcases a with ⟨T,G,H,r,sc,c,ms,ph,sp,b,ins,outs⟩
    cases ph <;> cases ins <;> try cases h
    rename_i m
    cases m <;> try cases h
    cases c with
    | none => cases h
    | some σ =>
      cases h
      refine ⟨σ,rfl,?_⟩
      exact checked encS keyS κ ⟨T,G,H,r,sc,some σ,ms,.checking d,sp,b,some (.response f),outs⟩ d f σ start next
  cases q with
  | deliver i =>
    fin_cases i
    · cases hit
    · erw [run (.deliver 1) borrow st (receiverStep true st) rfl]
      exact go st hit true
  | inject i m =>
    fin_cases i
    · let a := {st with fromSender := some m}
      erw [run (.inject 0 m) borrow st (receiverStep false a) rfl]
      exact go a hit false
    · cases hit
  | read | main | bind | first | challenge => cases hit


end Native
end Tail
end QromOT.BatchOT.FS
