module

public import EchoOT.ReceiverAfterChallenge
public import EchoOT.NativeCutMap
import all EchoOT.LocalUC
import all EchoOT.ReceiverAfterChallenge
import all EchoOT.SenderBeforeChoice
import all EchoOT.ReceiverBeforeFlight
import all EchoOT.NativeReplay
import all EchoOT.NativeCutMap
import all EchoOT.NativeReplayCuts
import all EchoOT.Execution

/-! The physical scheduler between receiving the challenge, delivering an echo, and receiving a late offer. -/
public section
namespace EchoOT.ReceiverAfterChallenge
open LocalUC NativeReplay NativeCutMap HonestSimulation
variable {O : Oracle} {n : ℕ} {K : Type} {P : Real.Primitives K}
variable (Q : OracleRoutines O n P) (H : O.Table n)

private theorem command_wire (s : St P) (q : Network.Query P) :
    Prod.map (Q.realReply H) id (wire (P := Q.bind H) s (Q.realQuery H q)) = wire s q := by
  cases q with
  | readSender j =>
    have conv (o : Option (SenderBeforeChoice.Packet P.ChallengeCipher P.MessageCipher P.Proof)) :
        Q.realReply H (.senderPacket (o.map (SenderBeforeChoice.unpack (P := Q.bind H)))) =
          .senderPacket (o.map (SenderBeforeChoice.unpack (P := P))) := by
      rcases o with _ | (_ | (v | v)) <;> rfl
    exact congrArg (fun reply => (reply,s)) (conv s.outgoing[j]?)
  | readReceiver j =>
    have conv (o : Option (Real.Branches K ⊕ P.Challenge)) :
        Q.realReply H (.receiverPacket (o.map (ReceiverBeforeFlight.unpack (P := Q.bind H)))) =
          .receiverPacket (o.map (ReceiverBeforeFlight.unpack (P := P))) := by
      rcases o with _ | (v | v) <;> rfl
    exact congrArg (fun reply => (reply,s)) (conv s.incoming[j]?)
  | injectSender msg => cases msg <;> rfl
  | injectReceiver msg => cases msg <;> rfl
  | deliverToSender =>
    cases h : s.incoming[s.nextSender]? <;> cases ph : s.phase <;>
      simp only [OracleRoutines.realQuery,wire,h,ph] <;> erw [h] <;> rfl
  | deliverToReceiver =>
    by_cases h : s.nextReceiver < s.outgoing.size <;>
      simp [OracleRoutines.realQuery,wire,h] <;> (first | erw [ite_eq_left h] | erw [ite_eq_right h]) <;> rfl

private theorem command_route (s : St P) (q : Execution.Command (Ideal.Input P.Message) (Network.Query P)) :
    Prod.map (Q.reply H) id (route (P := Q.bind H) s (Q.command H q)) = route s q := by
  cases q with
  | honestParty i x =>
    by_cases hi : i ∈ ({1} : Finset (Fin 2)) <;>
      simp [route, Execution.route, OracleRoutines.command, hi, Prod.map, OracleRoutines.reply] <;> rfl
  | corruptParty i x =>
    by_cases hi : i ∈ ({1} : Finset (Fin 2)) <;>
      simp [route, Execution.route, OracleRoutines.command, hi, Prod.map, OracleRoutines.reply] <;> rfl
  | network q =>
    have h := command_wire Q H s q
    change Prod.map (Q.reply H) id (Prod.map Execution.Reply.network id (wire (P := Q.bind H) s (Q.realQuery H q))) =
      Prod.map Execution.Reply.network id (wire s q)
    rw [← h]; cases wire (P := Q.bind H) s (Q.realQuery H q); rfl

private theorem command_cut (s : St P) (q : Execution.Command (Ideal.Input P.Message) (Network.Query P)) :
    cut (P := Q.bind H) s (Q.command H q) = cut s q := by
  cases q with
  | honestParty i x => fin_cases i <;> cases x <;> cases ph : s.phase <;> simp only [OracleRoutines.command,cut,ph] <;> rfl
  | corruptParty => rfl
  | network q => cases q with
    | deliverToSender =>
      cases ph : s.phase <;> cases h : s.incoming[s.nextSender]? with
      | none => simp only [OracleRoutines.command,OracleRoutines.realQuery,cut,ph,h]; (first | rfl | erw [h]; rfl)
      | some x => cases x <;> simp only [OracleRoutines.command,OracleRoutines.realQuery,cut,ph,h] <;> (first | rfl | erw [h]; rfl)
    | injectSender m | injectReceiver m => cases m <;> rfl
    | _ => rfl

section Native
variable (I : Instance O) (i : ℕ) (pub : I.Public i)
abbrev Base := I.primitives i pub
abbrev Short := St (Base I i pub)
variable (G : O.Table i)
@[expose] def endpoint : Endpoint O i (Short I i pub) where
  In := Ideal.Input (Base I i pub).Message
  Out := Ideal.Output (Base I i pub).Message
  NetQ := Network.Query (Base I i pub)
  NetR := Network.Reply (Base I i pub)
  partyInput := I.partyInput i pub
  partyOutput := I.partyOutput i pub
  networkQuery := I.realQuery i pub
  networkReply := I.realReply i pub
  route := route
  writes := none

def stop (s : Cursor O i (Short I i pub)) (q : Request) : Bool :=
  ((decoded (endpoint I i pub) q).bind (cut s.endpoint)).isSome

variable (ρ : Real.ReceiverTape ((I.routines i pub).bind G)) (σ : Real.SenderTape ((I.routines i pub).bind G))

theorem before_route (s : Short I i pub) (q : Execution.Command (Ideal.Input (Base I i pub).Message) (Network.Query (Base I i pub)))
    (before : cut s q = none) :
    (I.real i {1} pub G).route (native ρ σ s) q = Prod.map id (native ρ σ) (route (P := Base I i pub) s q) := by
  let := I.group i
  let := I.eqKey i
  let : DecidableEq ((I.routines i pub).bind G).Challenge := I.eqChallenge i pub
  change Prod.map ((I.routines i pub).reply G) id (Execution.real ((I.routines i pub).bind G) {1} (native ρ σ s) ((I.routines i pub).command G q)) = _
  rw [route_eq ρ σ s _ ((command_cut (I.routines i pub) G s q).trans before), ← command_route (I.routines i pub) G s q]
  cases route (P := (I.routines i pub).bind G) s ((I.routines i pub).command G q); rfl

/-- Classify the real decoded request using only the visible sequencing data. -/
def live (s : Network.State ((I.routines i pub).bind G)) :
    Execution.Command (Ideal.Input (Base I i pub).Message) (Network.Query (Base I i pub)) →
      Option (Event (Base I i pub).Challenge (Base I i pub).Message)
  | .network .deliverToSender =>
    match s.sender, s.fromReceiver[s.nextToSender]? with
    | .waitEcho _ offer, some (.echo x) => some (.echo x offer)
    | _,_ => none
  | .honestParty 0 (.offer a b) =>
    match s.sender with
    | .waitOffer _ => some (.late (fun j => Ideal.select a b j))
    | _ => none
  | _ => none

theorem live_eq (s : Short I i pub) (q : Execution.Command (Ideal.Input (Base I i pub).Message) (Network.Query (Base I i pub))) :
    live I i pub G (native ρ σ s) q = cut s q := by
  cases q with
  | corruptParty => rfl
  | honestParty j x => fin_cases j <;> cases x <;> cases ph : s.phase <;> simp [live,cut,native,phase,ph]
  | network q =>
    cases q with
    | deliverToSender =>
      cases ph : s.phase <;> cases h : s.incoming[s.nextSender]? with
      | none =>
        simp [live,cut,native,phase,ph,h]
        all_goals try erw [h]
        all_goals rfl
      | some x => cases x <;> simp [live,cut,native,phase,ph,h] <;> erw [h] <;> rfl
    | _ => rfl

def nativeStop (s : Cursor O i (Network.State ((I.routines i pub).bind G))) (q : Request) :=
  ((decoded (I.real i {1} pub G) q).bind (live I i pub G s.endpoint)).isSome

variable (Z A : Controller O) {R : Type} [Fintype R]

theorem replay_at (fuel : ℕ) (s : Cursor O i (Short I i pub)) :
    run (R := R) Z A (I.real i {1} pub G) (I.publicWord i {1} pub)
      (nativeStop I i pub G) fuel (cursorMap (native ρ σ) s) =
      NativeCutMap.map (leafMap (native ρ σ))
        (run Z A (endpoint I i pub) (I.publicWord i {1} pub) (stop I i pub) fuel s) := by
  apply run_map (I.real i {1} pub G) (route (P := Base I i pub)) (native ρ σ) Z A
    (I.publicWord i {1} pub) (nativeStop I i pub G) (stop I i pub)
  · intro c q
    change ((decoded (endpoint I i pub) q).bind (live I i pub G (native ρ σ c.endpoint))).isSome =
      ((decoded (endpoint I i pub) q).bind (cut c.endpoint)).isSome
    exact congrArg (fun f => ((decoded (endpoint I i pub) q).bind f).isSome)
      (funext (live_eq I i pub G ρ σ c.endpoint))
  · intro t q off cmd decode
    apply before_route
    change decoded (endpoint I i pub) q = some cmd at decode
    unfold stop at off
    rw [decode] at off
    change (cut (P := Base I i pub) t.endpoint cmd).isSome = false at off
    cases h : cut (P := Base I i pub) t.endpoint cmd <;> simp_all
theorem replay (s : Cursor O i (Short I i pub)) :
    compile (R := R) Z A (I.real i {1} pub G) (I.publicWord i {1} pub)
      (nativeStop I i pub G) (cursorMap (native ρ σ) s) =
      NativeCutMap.map (leafMap (native ρ σ))
        (compile Z A (endpoint I i pub) (I.publicWord i {1} pub) (stop I i pub) s) :=
  replay_at I i pub G ρ σ Z A (s.rank+1) s
end Native
end EchoOT.ReceiverAfterChallenge
