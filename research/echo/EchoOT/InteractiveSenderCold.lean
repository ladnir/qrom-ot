module

public import EchoOT.InteractiveSender
public import EchoOT.NativePreludeCut
import all EchoOT.NativePreludeCut
public import EchoOT.SenderBeforeChoiceNative
import all EchoOT.InteractiveSender
import all EchoOT.NativeSenderIdealReplay
import all EchoOT.NativeSenderIdealCursor
import all EchoOT.NativeSenderReceipt
import all EchoOT.PackedInstance
import all EchoOT.SenderBeforeChoiceNative
import all EchoOT.SenderBeforeChoice
import all EchoOT.SenderMachine
import all EchoOT.NativeCutMap
import all EchoOT.NativeVirtualPrelude
import all EchoOT.LocalUC
import all EchoOT.Ideal

/-! Replay the cold corrupt-sender interaction until the actual honest
choice command. An earlier output or exhaustion preserves its measured
residual and score. -/

public section

namespace EchoOT.InteractiveSender

open LocalUC PackedInstance NativeReplay NativeVirtualPrelude NativeVirtualCoupling
open NativeSenderIdealReplay HonestSimulation
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : Ports p B D) (i : ℕ) (A : p.Matrix i)

local notation "I" => instanceAt p B D ports
local notation "P" => primitives p B i A
local notation "N" => SenderBeforeChoice.endpoint I i A
local notation "cold" => SenderBeforeChoice.stop I i A

omit [∀ j, DecidableEq (Q j)] in
def beforeMap (s : SenderBeforeChoice.St P) : State p B i A :=
  (beforeState p B i A s,Ideal.initial _ {0})

variable (tape : SenderMachine.Tape (primitives p B i A))

set_option backward.isDefEq.respectTransparency false in
theorem cold_route (H : D.oracle.Table i) (s : SenderBeforeChoice.St P)
    (cmd : Execution.Command (Ideal.Input (primitives p B i A).Message) (Network.Query P))
    (before : SenderBeforeChoice.cut cmd = none) :
    roleRoute P tape (B.proofSystem i A) (D.tables i H) (beforeMap p B i A s) cmd =
      Prod.map id (beforeMap p B i A) (SenderBeforeChoice.route s cmd) := by
  cases cmd with
  | honestParty j cmd =>
    fin_cases j
    · rfl
    · cases cmd with
      | choose b => cases before
      | offer _ _ | poll | abort => rfl
  | corruptParty j cmd =>
    fin_cases j
    · cases cmd with
      | abort =>
        cases h : s.aborted with
        | false => simp [roleRoute,Execution.route,SenderBeforeChoice.route,
            SenderBeforeChoice.party,beforeMap,beforeState,SenderMachine.corruptInput,h,Array.map_push,
            SenderBeforeChoice.unpack]
        | true => simp [roleRoute,Execution.route,SenderBeforeChoice.route,
            SenderBeforeChoice.party,beforeMap,beforeState,SenderMachine.corruptInput,h]
      | choose _ | offer _ _ | poll => rfl
    · rfl
  | network q =>
    cases q with
    | readSender idx =>
      simp [roleRoute,Execution.route,SenderBeforeChoice.route,SenderBeforeChoice.wire,
        beforeMap,beforeState,SenderMachine.netStep,SenderMachine.sync,SenderMachine.Program.bind,
        SenderMachine.Program.run,Ideal.scheduleStep,Ideal.readiness,Ideal.initial]
    | readReceiver _ | deliverToSender | injectReceiver _ => rfl
    | deliverToReceiver =>
      simp [roleRoute,Execution.route,SenderBeforeChoice.route,SenderBeforeChoice.wire,
        beforeMap,beforeState,SenderMachine.netStep,SenderMachine.sync,SenderMachine.Program.bind,
        SenderMachine.Program.run,Ideal.scheduleStep,Ideal.readiness,Ideal.initial]
      cases s.outgoing[0]? <;> simp [SenderMachine.Program.run]
    | injectSender pkt =>
      cases h : s.aborted <;> simp [roleRoute,Execution.route,SenderBeforeChoice.route,
        SenderBeforeChoice.wire,beforeMap,beforeState,SenderMachine.netStep,SenderMachine.sync,
        SenderMachine.Program.bind,SenderMachine.Program.run,Ideal.scheduleStep,Ideal.readiness,
        Ideal.initial,h,Array.map_push,SenderBeforeChoice.unpack_pack]

set_option backward.isDefEq.respectTransparency false in
theorem cold_dispatch (H : D.oracle.Table i) (s : Cursor D.oracle i (SenderBeforeChoice.St P))
    (request : Request) (before : cold s request = false) :
    request.route (roleEndpoint p B D ports i A tape H) (cursorMap (beforeMap p B i A) s) =
      HonestSimulation.progressMap (beforeMap p B i A) (request.route N s) := by
  let M := roleEndpoint p B D ports i A tape H
  let f := beforeMap p B i A
  let route : Route (U := SenderBeforeChoice.St P) M := SenderBeforeChoice.route
  have old : withRoute M route = N := rfl
  rw [← old]
  apply NativeCutMap.dispatch M route f
  intro cmd got
  have dec : NativeCutMap.decoded N request = some cmd := got
  have off : (SenderBeforeChoice.cut cmd).isSome = false := by
    simpa only [SenderBeforeChoice.stop,dec,Option.bind_some] using before
  have offered : SenderBeforeChoice.cut cmd = none := by
    cases trade : SenderBeforeChoice.cut cmd with
    | none => rfl
    | some out => rw [trade] at off; contradiction
  exact cold_route p B D i A tape H s.endpoint cmd offered

set_option backward.isDefEq.respectTransparency false in
theorem cold_choice (H : D.oracle.Table i) (s : Cursor D.oracle i (SenderBeforeChoice.St P))
    (raw : Word) (b : Bool) (choice : ((I).partyInput i A).decode raw = some (.choose b)) :
    envStep (roleEndpoint p B D ports i A tape H) (cursorMap (beforeMap p B i A) s) (.party 1 raw) =
      .resume ⟨(beforeState p B i A s.endpoint,NativeSenderIdealReplay.chosen P b),
        s.table,s.next,.reply [],s.envLeft - 1,s.sideLeft⟩ := by
  simp only [envStep,routeWord,roleEndpoint,withRoute]
  erw [choice]
  rfl

variable (Z Adv : Controller D.oracle) {R : Type} [Fintype R]

local notation "word" => Instance.publicWord I i {0} A

set_option backward.isDefEq.respectTransparency false in
/-- Up to the honest choice, the full logical simulator and the stopped
cold router give exactly the same joint quantum residual at every leaf. -/
theorem cold_score (H : D.oracle.Table i)
    (s : Cursor D.oracle i (SenderBeforeChoice.St P)) (v : World Z Adv (R := R) i) :
    let M := roleEndpoint p B D ports i A tape H
    let side := InteractiveSender.side p B D ports i A tape
    let pre := synchronize p B D i A tape
    let f := beforeMap p B i A
    (NativeReplay.run Z Adv N word cold (s.rank+1) s).score (fillCut Z Adv M side pre word f) v =
      NativeVirtualPrelude.accept Z Adv M side pre word (cursorMap f s) v := by
  dsimp only
  refine cutScore Z Adv (roleEndpoint p B D ports i A tape H) (InteractiveSender.side p B D ports i A tape)
    (synchronize p B D i A tape) word (beforeMap p B i A) N cold (fun _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ (s.rank+1) s trivial v (by omega)
  · intro t _ _ _
    have stay := synchronize_ready p B D i A tape (cursorMap (beforeMap p B i A) t)
      (.inr (show Ideal.readiness (Ideal.initial _ {0}) = .waiting from rfl))
    unfold prepared
    rw [stay]
  · intro t a _ off
    have same := cold_dispatch p B D ports i A tape H t (.environment a) off
    cases move : envStep N t a <;> simpa only [Request.route,move,progressMap,mapProgress] using same
  · intros
    trivial
  · intro t a _ off
    have same := cold_dispatch p B D ports i A tape t.table t (.side a) off
    change Progress.resume (sideStep _ _ _) = Progress.resume _ at same
    exact Progress.resume.inj same
  · intros
    trivial
  · intros
    trivial

end EchoOT.InteractiveSender
