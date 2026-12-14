module

public import EchoOT.NativeSenderChoiceFlight
public import EchoOT.HonestSimulationContext
import all EchoOT.LocalUC
import all EchoOT.Real
import all EchoOT.Network
import all EchoOT.Execution
import all EchoOT.NativeSenderChoiceFlight

/-!
# Forget consumed private tape after the honest choice

After the first flight the honest receiver uses its retained secret.
Its opposite address and error vector have already served their purpose.
The corrupt sender does not run an honest endpoint. Changing its unused
honest tape or the consumed receiver fields preserves every subsequent reply.
-/

public section

namespace EchoOT.NativeSenderChoiceSuffix

open Cslib.Quantum LocalUC

variable {K : Type} (P : Real.Primitives K)

@[expose] def retape (a : K) (err : P.Error) (t : Real.SenderTape P) (s : Network.State P) : Network.State P :=
  { s with receiverTape := {s.receiverTape with opposite := a, error := err}, senderTape := t }

@[expose] def started (s : Network.State P) : Prop := s.receiver ≠ .waitChoice

section Typed

variable [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge]

omit [DecidableEq P.Challenge] in
private theorem receiver_step (ρ : Real.ReceiverTape P) (r : Real.ReceiverState P)
    (live : r ≠ .waitChoice) (event : Real.ReceiverEvent P) (a : K) (err : P.Error) :
    Real.receiverStep P {ρ with opposite := a, error := err} r event = Real.receiverStep P ρ r event ∧
      (Real.receiverStep P ρ r event).2 ≠ .waitChoice := by
  cases r with
  | waitChoice => exact False.elim (live rfl)
  | waitChallenge b t =>
    cases event with
    | choose j | failure => simp [Real.receiverStep]
    | incoming packet =>
      cases packet with
      | payloads => simp [Real.receiverStep]
      | challenge c π =>
        cases h : P.verify t (Real.keys P t) c π <;> simp [Real.receiverStep,h]
  | waitPayloads b =>
    cases event with
    | choose j | failure => simp [Real.receiverStep]
    | incoming packet => cases packet <;> simp [Real.receiverStep]
  | closed => cases event <;> simp [Real.receiverStep]

omit [DecidableEq P.Challenge] in
private theorem receiver_activate (s : Network.State P) (live : started P s)
    (event : Real.ReceiverEvent P) (a : K) (err : P.Error) (τ : Real.SenderTape P) :
    Network.receiverActivate event (retape P a err τ s) = retape P a err τ (Network.receiverActivate event s) ∧
      started P (Network.receiverActivate event s) := by
  obtain ⟨same,still⟩ := receiver_step P s.receiverTape s.receiver live event a err
  have step : Real.receiverStep P (retape P a err τ s).receiverTape (retape P a err τ s).receiver event =
      Real.receiverStep P s.receiverTape s.receiver event := same
  cases result : Real.receiverStep P s.receiverTape s.receiver event with
  | mk action next =>
    rw [result] at still
    simp only [Network.receiverActivate, step, result]
    cases action <;> exact ⟨rfl,still⟩

private theorem party (s : Network.State P) (live : started P s) (i : Fin 2)
    (q : Ideal.Input P.Message) (a : K) (err : P.Error) (τ : Real.SenderTape P) :
    Network.partyStep {0} i q (retape P a err τ s) =
      Prod.map id (retape P a err τ) (Network.partyStep {0} i q s) ∧
      started P (Network.partyStep {0} i q s).2 := by
  fin_cases i
  · cases q with
    | offer | choose | poll => exact ⟨rfl,live⟩
    | abort =>
      have active : s.receiver ≠ .waitChoice := live
      cases eq : s.senderAborted <;>
        simp [Network.partyStep, Network.corruptAbort, started, retape, eq, active, Prod.map]
  · cases q with
    | offer | abort | poll => exact ⟨rfl,live⟩
    | choose b =>
      obtain ⟨eq,ok⟩ := receiver_activate P s live (.choose b) a err τ
      exact ⟨congrArg (fun st => (none,st)) eq, ok⟩

private def eventOf : Network.SenderWire P → Real.ReceiverEvent P
  | .packet msg => .incoming msg
  | .abort => .failure

omit [DecidableEq P.Challenge] in
private theorem receiver_delivery (s : Network.State P) (live : started P s) (a : K) (err : P.Error) (τ : Real.SenderTape P) :
    Network.deliverToReceiver {0} (retape P a err τ s) =
      Prod.map id (retape P a err τ) (Network.deliverToReceiver {0} s) ∧
      started P (Network.deliverToReceiver {0} s).2 := by
  cases packet : s.fromSender[s.nextToReceiver]? with
  | none => simp [Network.deliverToReceiver,retape,packet,Prod.map,live]
  | some wire =>
    let t := {s with nextToReceiver := s.nextToReceiver + 1}
    let e := eventOf P wire
    obtain ⟨eq,ok⟩ := receiver_activate P t live e a err τ
    have left : Network.deliverToReceiver {0} (retape P a err τ s) =
        (.ok,Network.receiverActivate e (retape P a err τ t)) := by
      cases phase : s.receiver with
      | waitChoice => exact False.elim (live phase)
      | waitChallenge | waitPayloads | closed =>
        cases wire <;> simp [Network.deliverToReceiver,retape,packet,phase,t,e,eventOf]
    have right : Network.deliverToReceiver {0} s = (.ok,Network.receiverActivate e t) := by
      cases phase : s.receiver with
      | waitChoice => exact False.elim (live phase)
      | waitChallenge | waitPayloads | closed =>
        cases wire <;> simp [Network.deliverToReceiver,packet,phase,t,e,eventOf]
    rw [left,right]
    exact ⟨congrArg (fun st => (Network.Reply.ok,st)) eq, ok⟩

private theorem network (s : Network.State P) (live : started P s) (q : Network.Query P) (a : K) (err : P.Error) (τ : Real.SenderTape P) :
    Network.netStep {0} q (retape P a err τ s) = Prod.map id (retape P a err τ) (Network.netStep {0} q s) ∧
      started P (Network.netStep {0} q s).2 := by
  cases q with
  | readSender | readReceiver => exact ⟨rfl,live⟩
  | deliverToSender =>
    have active : s.receiver ≠ .waitChoice := live
    cases packet : s.fromReceiver[s.nextToSender]? <;>
      simp [Network.netStep, Network.deliverToSender, retape, packet, Prod.map, started, active]
  | deliverToReceiver => exact receiver_delivery P s live a err τ
  | injectSender packet =>
    have active : s.receiver ≠ .waitChoice := live
    cases h : s.senderAborted <;> simp [Network.netStep, retape, h, Prod.map, started, active]
  | injectReceiver => exact ⟨rfl,live⟩

theorem typed_route (s : Network.State P) (live : started P s)
    (q : Execution.Command (Ideal.Input P.Message) (Network.Query P)) (a : K) (err : P.Error) (τ : Real.SenderTape P) :
    Execution.real P {0} (retape P a err τ s) q = Prod.map id (retape P a err τ) (Execution.real P {0} s q) ∧
      started P (Execution.real P {0} s q).2 := by
  cases q with
  | honestParty i input =>
    by_cases corrupt : i ∈ ({0} : Finset (Fin 2))
    · simp [Execution.real, Execution.route, corrupt, Prod.map, live]
    · obtain ⟨eq,ok⟩ := party P s live i input a err τ
      simp only [Execution.real, Execution.route, corrupt, ↓reduceIte, eq]
      exact ⟨by cases Network.partyStep ({0} : Finset (Fin 2)) i input s; rfl,ok⟩
  | corruptParty i input =>
    by_cases corrupt : i ∈ ({0} : Finset (Fin 2))
    · obtain ⟨eq,ok⟩ := party P s live i input a err τ
      simp only [Execution.real, Execution.route, corrupt, ↓reduceIte, eq]
      exact ⟨by cases Network.partyStep ({0} : Finset (Fin 2)) i input s; rfl,ok⟩
    · simp [Execution.real, Execution.route, corrupt, Prod.map, live]
  | network req =>
    obtain ⟨eq,ok⟩ := network P s live req a err τ
    simp only [Execution.real, Execution.route, eq]
    exact ⟨by cases Network.netStep ({0} : Finset (Fin 2)) req s; rfl,ok⟩

end Typed

section Native

open HonestSimulation

variable {O : Oracle} (I : Instance O) (n : ℕ) (p : I.Public n) (G : O.Table n)

abbrev Bound := (I.routines n p).bind G
abbrev EndpointState := Network.State (Bound I n p G)

theorem bound_route (s : EndpointState I n p G) (live : started (Bound I n p G) s)
    (q : Execution.Command (Ideal.Input (I.primitives n p).Message) (Network.Query (I.primitives n p)))
    (a : I.K n) (err : (Bound I n p G).Error) (τ : Real.SenderTape (Bound I n p G)) :
    (I.real n {0} p G).route (retape (Bound I n p G) a err τ s) q =
      Prod.map id (retape (Bound I n p G) a err τ) ((I.real n {0} p G).route s q) ∧
      started (Bound I n p G) ((I.real n {0} p G).route s q).2 := by
  let := I.group n
  let := I.eqKey n
  let : DecidableEq (Bound I n p G).Challenge := I.eqChallenge n p
  let P := Bound I n p G
  let R := I.routines n p
  have eq := typed_route P s live (R.command G q) a err τ
  change Prod.map (R.reply G) id (Execution.real P {0} (retape P a err τ s) (R.command G q)) =
      Prod.map id (retape P a err τ) (Prod.map (R.reply G) id (Execution.real P {0} s (R.command G q))) ∧
      started P (Execution.real P {0} s (R.command G q)).2
  rw [eq.1]
  exact ⟨by cases Execution.real P ({0} : Finset (Fin 2)) s (R.command G q); rfl,eq.2⟩

variable (Z A : Controller O) {R : Type} [Fintype R]

/-- Arbitrary native schedules have identical acceptance once the hidden
sample has been consumed and the receiver is beyond its choice state. -/
theorem accept_retape (s : Cursor O n (EndpointState I n p G))
    (live : started (Bound I n p G) s.endpoint) (a : I.K n)
    (err : (Bound I n p G).Error) (τ : Real.SenderTape (Bound I n p G)) (v : EuclideanSpace ℂ (Joint Z A n R)) :
    accept Z A (I.real n {0} p G) (I.publicWord n {0} p)
      (cursorMap (retape (Bound I n p G) a err τ) s) v =
      accept Z A (I.real n {0} p G) (I.publicWord n {0} p) s v := by
  let P := Bound I n p G
  let M := I.real n {0} p G
  let carry : Route (U := {s : EndpointState I n p G // started P s}) M := fun t q =>
    ((M.route t.val q).1,⟨(M.route t.val q).2,(bound_route I n p G t.val t.property q a err τ).2⟩)
  let u : Cursor O n {s : EndpointState I n p G // started P s} :=
    ⟨⟨s.endpoint,live⟩,s.table,s.next,s.mail,s.envLeft,s.sideLeft⟩
  have first : ∀ t q, M.route t.val q = Prod.map id Subtype.val (carry t q) := by
    intro t q
    rfl
  have second : ∀ t q, M.route (retape P a err τ t.val) q =
      Prod.map id (fun u => retape P a err τ u.val) (carry t q) := by
    intro t q
    exact (bound_route I n p G t.val t.property q a err τ).1
  exact (accept_map M carry (fun t => retape P a err τ t.val) second Z A _ u v).trans
    (accept_map M carry Subtype.val first Z A _ u v).symm

end Native

section Installed

open HonestSimulation NativeReplay NativeReplayScheduler NativeSenderChoice NativeSenderChoiceFlight
open SenderProgramming

variable {K Q V Pad : ℕ → Type}
  [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
variable (D : ProofDomains.Family K Q V Pad) (i : ℕ) (I : Instance D.oracle) (p : I.Public i)
variable (G : D.oracle.Table i)
variable (ρ : Real.ReceiverTape ((I.routines i p).bind G)) (σ : Real.SenderTape ((I.routines i p).bind G))
variable (Z A : Controller D.oracle) {R : Type} [Fintype R]

theorem install_started (G' : D.oracle.Table i) (s : Snapshot (Short D i I p))
    (issued : Flight (I.K i)) (existsChoice : issued ≠ .waiting) :
    started (Bound I i p G') (install D i I p G ρ σ G' s issued).endpoint := by
  cases issued with
  | waiting => exact False.elim (existsChoice rfl)
  | abort b | sent b t => simp [install, resumeFlight, started]

/-- The continuation can retain only the receiver's secret after the public flight. -/
theorem resumeScore_retape_unused (G' : D.oracle.Table i) (s : Snapshot (Short D i I p))
    (issued : Flight (I.K i)) (existsChoice : issued ≠ .waiting) (a : I.K i)
    (err : (Bound I i p G).Error) (τ : Real.SenderTape (Bound I i p G)) (v : World Z A (R := R) i) :
    resumeScore D i I p G {ρ with opposite := a, error := err} τ Z A G' s issued v =
      resumeScore D i I p G ρ σ Z A G' s issued v := by
  let cursor := install D i I p G ρ σ G' s issued
  let τ' : Real.SenderTape (Bound I i p G') := ⟨τ.challenge, τ.challengeCoins, τ.proofCoins, τ.messageCoins⟩
  have same : install D i I p G {ρ with opposite := a, error := err} τ G' s issued =
      cursorMap (retape (Bound I i p G') a err τ') cursor := by
    unfold cursor install cursorMap retape
    cases issued <;> rfl
  unfold resumeScore
  rw [same]
  exact accept_retape I i p G' Z A cursor (install_started D i I p G ρ σ G' s issued existsChoice) a err τ' v

theorem resumeScore_retape (G' : D.oracle.Table i) (s : Snapshot (Short D i I p))
    (issued : Flight (I.K i)) (existsChoice : issued ≠ .waiting) (a : I.K i)
    (v : World Z A (R := R) i) :
    resumeScore D i I p G {ρ with opposite := a} σ Z A G' s issued v =
      resumeScore D i I p G ρ σ Z A G' s issued v :=
  resumeScore_retape_unused D i I p G ρ σ Z A G' s issued existsChoice a ρ.error σ v

end Installed

end EchoOT.NativeSenderChoiceSuffix
