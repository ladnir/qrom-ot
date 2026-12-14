module

public import EchoOT.NativeImplementationReceiverPrefixScore
import all EchoOT.LocalUC
import all EchoOT.NativeReceiverFlight
import all EchoOT.ReceiverBeforeFlightNative
import all EchoOT.ReceiverBeforeFlight
import all EchoOT.NativeCutMap
import all EchoOT.Execution
import all EchoOT.NativeImplementationReceiverCutScore

/-! The fixed private receiver tape and initial shared table specify one
whole virtual ideal execution, including histories without a first flight. -/

public section
namespace EchoOT.NativeImplementation.Receiver

open LocalUC PackedInstance ReceiverMachine NativeReplay NativeReplayScheduler HonestSimulation
open NativeVirtualCoupling NativeCutMap
open scoped Classical
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, DecidableEq (Q j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : PackedInstance.Ports p B D) (i : ℕ) (pub : p.Matrix i)
  (ρ : ReceiverMachine.Tape (primitives p B i pub) (SC i))

local notation "I" => instanceAt p B D ports
local notation "Prim" => primitives p B i pub
local notation "Before" => ReceiverBeforeFlight.Short I i pub
local notation "Role" => Macro p B i pub
local notation "VStep" => virtualStepper p B D ports i pub ρ
local notation "M" => macroEndpoint p B D ports i pub
local notation "L" => ReceiverBeforeFlight.endpoint I i pub
local notation "word" => Instance.publicWord I i {1} pub

structure BeforeAlign (s : Cursor D.oracle i Before) (t : Cursor D.oracle i Role) : Prop where
  state : BeforeRelated Prim s.endpoint t.endpoint
  table : s.table = t.table
  owner : s.next = t.next
  mail : s.mail = t.mail
  envLeft : s.envLeft = t.envLeft
  sideLeft : s.sideLeft = t.sideLeft

noncomputable def firstStop (s : Cursor D.oracle i Before) (q : NativeReplay.Request) : Bool :=
  NativeReceiverFlight.halt I i pub (Snapshot.capture s) q

theorem firstEnv (s : Cursor D.oracle i Before) (t : Cursor D.oracle i Role)
    (aligned : BeforeAlign p B D ports i pub s t) (a : EnvAction) :
    firstStop p B D ports i pub s (.environment a) = false ∧
      match envStep L s a,envStep M t a with
      | .done a,.done b => a = b
      | .resume x,.resume y => BeforeAlign p B D ports i pub x y
      | _,_ => False := by
  cases a with
  | output b => exact ⟨rfl,rfl⟩
  | send w => exact ⟨rfl,⟨aligned.state,aligned.table,rfl,rfl,congrArg (·-1) aligned.envLeft,aligned.sideLeft⟩⟩
  | invalid => exact ⟨rfl,⟨aligned.state,aligned.table,aligned.owner,rfl,congrArg (·-1) aligned.envLeft,aligned.sideLeft⟩⟩
  | party j w =>
    cases h : ((I).partyInput i pub).decode w with
    | none =>
      simp only [firstStop,NativeReceiverFlight.halt,decoded,ReceiverBeforeFlight.endpoint,h,
        envStep,routeWord,macroEndpoint,withRoute,ReceiverAfterChallenge.endpoint,acknowledge]
      exact ⟨rfl,⟨aligned.state,aligned.table,aligned.owner,rfl,congrArg (·-1) aligned.envLeft,aligned.sideLeft⟩⟩
    | some x =>
      simp only [firstStop,NativeReceiverFlight.halt,decoded,ReceiverBeforeFlight.endpoint,h,
        envStep,routeWord,macroEndpoint,withRoute,ReceiverAfterChallenge.endpoint,call]
      fin_cases j
      · have rel := sender_before Prim s.endpoint t.endpoint x aligned.state
        have no : (ReceiverBeforeFlight.party 0 x s.endpoint).1 = none := by
          cases x <;> cases ph : s.endpoint.phase with
          | closed => simp [ReceiverBeforeFlight.party,ph]
          | waiting m => cases m <;> simp [ReceiverBeforeFlight.party,ph]
        simp [ReceiverBeforeFlight.route,Execution.route,no,encodeReply,acknowledge]
        exact ⟨rfl,⟨rel,aligned.table,aligned.owner,rfl,congrArg (·-1) aligned.envLeft,aligned.sideLeft⟩⟩
      · exact ⟨rfl,⟨aligned.state,aligned.table,aligned.owner,rfl,congrArg (·-1) aligned.envLeft,aligned.sideLeft⟩⟩

theorem firstSide (s : Cursor D.oracle i Before) (t : Cursor D.oracle i Role)
    (aligned : BeforeAlign p B D ports i pub s t) (a : SideAction)
    (miss : firstStop p B D ports i pub s (.side a) = false) :
    BeforeAlign p B D ports i pub (sideStep L s a) ((VStep).step t a) := by
  have ordinary : BeforeAlign p B D ports i pub
      ⟨s.endpoint,s.table,s.next,.reply [],s.envLeft,s.sideLeft-1⟩
      ⟨t.endpoint,t.table,t.next,.reply [],t.envLeft,t.sideLeft-1⟩ :=
    ⟨aligned.state,aligned.table,aligned.owner,rfl,aligned.envLeft,congrArg (·-1) aligned.sideLeft⟩
  change BeforeAlign p B D ports i pub (sideStep L s a) (macroSide p B D ports i pub ρ t a)
  cases a with
  | send w => exact ⟨aligned.state,aligned.table,rfl,rfl,aligned.envLeft,congrArg (·-1) aligned.sideLeft⟩
  | halt => exact ⟨aligned.state,aligned.table,rfl,rfl,aligned.envLeft,rfl⟩
  | program w => exact ordinary
  | invalid => exact ordinary
  | party j w =>
    cases h : ((I).partyInput i pub).decode w with
    | none =>
      simp only [macroSide,sideStep,routeWord,macroEndpoint,withRoute,ReceiverAfterChallenge.endpoint,
        ReceiverBeforeFlight.endpoint,h,acknowledge]
      exact ordinary
    | some x =>
      simp only [macroSide,sideStep,routeWord,macroEndpoint,withRoute,ReceiverAfterChallenge.endpoint,
        ReceiverBeforeFlight.endpoint,h,call,acknowledge,encodeReply]
      fin_cases j
      · exact ordinary
      · cases x <;> exact ordinary
  | schedule w =>
    cases h : ((I).realQuery i pub).decode w with
    | none =>
      simp only [macroSide,sideStep,ReceiverBeforeFlight.endpoint,h,acknowledge]
      exact ordinary
    | some q =>
      have notCut : ReceiverBeforeFlight.cut s.endpoint (.network q) = none := by
        simp only [firstStop,NativeReceiverFlight.halt,decoded,ReceiverBeforeFlight.endpoint,h,Option.map_some] at miss
        change (ReceiverBeforeFlight.cut s.endpoint (.network q)).isSome = false at miss
        exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp miss)
      have net := network_before Prim (B.proofSystem i pub) ρ (fun _ => false)
        (D.tables i t.table) s.endpoint t.endpoint q aligned.state notCut
      simp only [macroSide,sideStep,ReceiverBeforeFlight.endpoint,h,call,macroNetwork,
        ReceiverBeforeFlight.route,Execution.route,acknowledge,encodeReply]
      generalize hNet : (ReceiverMachine.netStep Prim (B.proofSystem i pub) ρ (fun _ => false)
        t.endpoint.1 q).run (D.tables i t.table) t.endpoint.2 = result at net ⊢
      generalize hWire : ReceiverBeforeFlight.wire s.endpoint q = next at net ⊢
      obtain ⟨⟨answer,actor⟩,G,ideal⟩ := result
      obtain ⟨reply,shadow⟩ := next
      obtain ⟨ok,same,related⟩ := net
      erw [hWire] at ok related
      change G = D.tables i t.table at same
      change answer = reply at ok
      rw [same,Equiv.symm_apply_apply,ok]
      exact ⟨related,aligned.table,aligned.owner,rfl,aligned.envLeft,congrArg (·-1) aligned.sideLeft⟩

variable (Z A : Controller D.oracle) {R : Type} [Fintype R]

theorem whole_prefix_transport : PrefixTransport Z A L M VStep word (firstStop p B D ports i pub)
    (BeforeAlign p B D ports i pub) (firstRead (R := R) p B D ports i pub ρ Z A) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro s t pair
    exact ⟨pair.owner,pair.envLeft,pair.sideLeft,pair.mail,pair.table⟩
  · intro s t pair
    exact ⟨pair.state,pair.table,rfl,rfl,pair.envLeft,pair.sideLeft⟩
  · intro s t a pair
    obtain ⟨miss,aligned⟩ := firstEnv p B D ports i pub s t pair a
    refine ⟨miss,?_⟩
    cases h₁ : envStep L s a <;> cases h₂ : envStep M t a <;>
      simp only [h₁,h₂] at aligned <;> exact aligned
  · intro s t a pair miss
    exact firstSide p B D ports i pub ρ s t pair a miss
  · intro s t a pair stop ψ
    have found : (NativeReceiverFlight.packet I i pub (.pending (Snapshot.capture s) (.side a))).isSome = true := stop
    obtain ⟨addr,issued⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨w,command,score⟩ := first_read_step p B D ports i pub ρ Z A s t.endpoint pair.state
      (.side a) addr issued ψ
    have eq : cursorMap (fun _ => t.endpoint) s = t := by
      cases t
      simp only [cursorMap] at *
      rw [pair.table,pair.owner,pair.mail,pair.envLeft,pair.sideLeft]
    have action : a = .schedule w := NativeReplay.Request.side.inj command
    rw [action,eq] at score
    simpa only [action] using score
  · intro ψ; rfl
  · intro b ψ; rfl

/-- For a fixed tape and shared table, the complete stopped native split
replay equals the table-changing virtual ideal receiver's acceptance. -/
theorem whole_virtual_score (s : Cursor D.oracle i Before) (t : Cursor D.oracle i Role)
    (pair : BeforeAlign p B D ports i pub s t) (ψ : World Z A (R := R) i) :
    (NativeReplay.run Z A L word (firstStop p B D ports i pub) (s.rank+1) s).score
        (firstRead p B D ports i pub ρ Z A) ψ = virtualAccept Z A M VStep word t ψ :=
  score_virtual_prefix Z A L M VStep word (firstStop p B D ports i pub)
    (BeforeAlign p B D ports i pub) (firstRead p B D ports i pub ρ Z A)
    (whole_prefix_transport (R := R) p B D ports i pub ρ Z A) (s.rank+1) s t pair ψ (Nat.lt_succ_self _)

/-- A checked local circuit coupling for the shared simulator gives the
whole fixed-tape score directly from the original native initial score. -/
theorem whole_physical_score {U : Type} (Sim : Controller D.oracle) (physical : Endpoint D.oracle i U)
    (coupling : NativeVirtualCoupling.Coupling Z A Sim M physical VStep word (R := R))
    (s : Cursor D.oracle i Before) (t : Cursor D.oracle i Role)
    (actual : Cursor D.oracle i U) (ψ : World Z A (R := R) i) (φ : World Z Sim (R := R) i)
    (pair : BeforeAlign p B D ports i pub s t) (rel : coupling.related t ψ actual φ) :
    (NativeReplay.run Z A L word (firstStop p B D ports i pub) (s.rank+1) s).score
        (firstRead p B D ports i pub ρ Z A) ψ = LocalUC.accept Z Sim physical word actual φ :=
  (whole_virtual_score p B D ports i pub ρ Z A s t pair ψ).trans
    (NativeVirtualCoupling.Coupling.accept_eq Z A Sim M physical VStep word coupling t ψ actual φ rel)

end EchoOT.NativeImplementation.Receiver
