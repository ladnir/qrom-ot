module

public import EchoOT.SenderBeforeChoice
public import EchoOT.NativeCutMap
import all EchoOT.LocalUC
import all EchoOT.SenderBeforeChoice
import all EchoOT.NativeReplay
import all EchoOT.NativeCutMap
import all EchoOT.NativeReplayCuts
import all EchoOT.Execution

/-!
# The actual stopped prefix with a tape-independent classical router

The network scheduler can enqueue packets or an abort, delay, read logs repeatedly
and terminate before the receiver chooses a bit. On every such branch only the native controllers
query the oracle before the cut. All clocks, amplitudes and pending commands survive
the change of representation.
-/
public section
namespace EchoOT.SenderBeforeChoice
open LocalUC NativeReplay NativeCutMap HonestSimulation
variable {O : Oracle} {n : ℕ} {K : Type} {P : Real.Primitives K}
variable (Q : OracleRoutines O n P) (H : O.Table n)

private theorem command_wire (s : St P) (q : Network.Query P) :
    Prod.map (Q.realReply H) id (wire (P := Q.bind H) s (Q.realQuery H q)) = wire s q := by
  cases q with
  | readSender j =>
    have conv (o : Option (Packet P.ChallengeCipher P.MessageCipher P.Proof)) :
        Q.realReply H (.senderPacket (o.map (unpack (P := Q.bind H)))) =
          .senderPacket (o.map (unpack (P := P))) := by
      rcases o with _ | (_ | (⟨c,π⟩ | c)) <;> rfl
    exact congrArg (fun reply => (reply,s)) (conv s.outgoing[j]?)
  | readReceiver | deliverToSender | deliverToReceiver => rfl
  | injectReceiver msg => cases msg <;> rfl
  | injectSender msg =>
    rcases s with ⟨log,ab⟩
    cases msg <;> cases ab <;> rfl

private theorem command_route (s : St P) (q : Execution.Command (Ideal.Input P.Message) (Network.Query P)) :
    Prod.map (Q.reply H) id (route (P := Q.bind H) s (Q.command H q)) = route s q := by
  cases q with
  | honestParty i x =>
    by_cases hi : i ∈ ({0} : Finset (Fin 2)) <;>
      simp [route, Execution.route, OracleRoutines.command, hi, Prod.map, OracleRoutines.reply] <;> rfl
  | corruptParty i x =>
    by_cases hi : i ∈ ({0} : Finset (Fin 2)) <;>
      simp [route, Execution.route, OracleRoutines.command, hi, Prod.map, OracleRoutines.reply] <;> rfl
  | network q =>
    have h := command_wire Q H s q
    change Prod.map (Q.reply H) id (Prod.map Execution.Reply.network id (wire (P := Q.bind H) s (Q.realQuery H q))) =
      Prod.map Execution.Reply.network id (wire s q)
    rw [← h]; cases wire (P := Q.bind H) s (Q.realQuery H q); rfl

private theorem command_cut (q : Execution.Command (Ideal.Input P.Message) (Network.Query P)) :
    cut (P := Q.bind H) (Q.command H q) = cut q := by
  cases q with
  | honestParty i x => cases x <;> rfl
  | corruptParty => rfl
  | network q => cases q with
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

def stop (_s : Cursor O i (Short I i pub)) (q : Request) : Bool :=
  ((decoded (endpoint I i pub) q).bind (cut (P := Base I i pub))).isSome

variable (ρ : Real.ReceiverTape ((I.routines i pub).bind G)) (σ : Real.SenderTape ((I.routines i pub).bind G))

theorem before_route (s : Short I i pub) (q : Execution.Command (Ideal.Input (Base I i pub).Message) (Network.Query (Base I i pub)))
    (before : cut q = none) :
    (I.real i {0} pub G).route (native ((I.routines i pub).bind G) ρ σ s) q = Prod.map id (native ((I.routines i pub).bind G) ρ σ) (route (P := Base I i pub) s q) := by
  let := I.group i
  let := I.eqKey i
  let : DecidableEq ((I.routines i pub).bind G).Challenge := I.eqChallenge i pub
  change Prod.map ((I.routines i pub).reply G) id (Execution.real ((I.routines i pub).bind G) {0} (native ((I.routines i pub).bind G) ρ σ s) ((I.routines i pub).command G q)) = _
  rw [route_agrees ρ σ s _ ((command_cut (I.routines i pub) G q).trans before), ← command_route (I.routines i pub) G s q]
  cases route (P := (I.routines i pub).bind G) s ((I.routines i pub).command G q); rfl

theorem stop_eq (s : Cursor O i (Short I i pub)) (q : Request) :
    (honestChoice I i pub G (cursorMap (native ((I.routines i pub).bind G) ρ σ) s) q).isSome =
      stop I i pub s q := by
  cases q with
  | environment a =>
    cases a with
    | party j w =>
      by_cases hj : j = 1
      · subst j
        cases h : (I.partyInput i pub).decode w with
        | none => simp [stop,decoded,endpoint,h,honestChoice]
        | some cmd => cases cmd <;> simp [stop,decoded,endpoint,h,cut,honestChoice,cursorMap,native]
      · cases h : (I.partyInput i pub).decode w with
        | none => simp [stop,decoded,endpoint,h,honestChoice,hj]
        | some cmd => cases cmd <;> simp [stop,decoded,endpoint,h,cut,honestChoice,hj]
    | _ => rfl
  | side a =>
    cases a with
    | party j w => cases h : (I.partyInput i pub).decode w <;>
        simp [stop,decoded,endpoint,h,cut,honestChoice]
    | schedule w => cases h : (I.realQuery i pub).decode w <;>
        simp [stop,decoded,endpoint,h,cut,honestChoice]
    | _ => rfl

variable (Z A : Controller O) {R : Type} [Fintype R]

theorem choicePrefix_eq (s : Cursor O i (Short I i pub)) :
    choicePrefix (R := R) I i pub G Z A (cursorMap (native ((I.routines i pub).bind G) ρ σ) s) =
      NativeCutMap.map (leafMap (native ((I.routines i pub).bind G) ρ σ))
        (compile Z A (endpoint I i pub) (I.publicWord i {0} pub) (stop I i pub) s) := by
  unfold choicePrefix
  rw [compileMeasured_eq]
  apply run_map (I.real i {0} pub G) (route (P := Base I i pub)) (native ((I.routines i pub).bind G) ρ σ) Z A _ _ _ (stop_eq I i pub G ρ σ)
  intro t q off cmd decode
  apply before_route
  change decoded (endpoint I i pub) q = some cmd at decode
  unfold stop at off
  rw [decode] at off
  change (cut (P := Base I i pub) cmd).isSome = false at off
  cases h : cut (P := Base I i pub) cmd <;> simp_all
end Native
end EchoOT.SenderBeforeChoice
