module

public import EchoOT.NativeImplementationReceiverMacro
import all EchoOT.ReceiverMachine
import all EchoOT.LocalUC
import all EchoOT.ReceiverAfterChallengeNative

/-! After delivery of the first address pair or a terminal rejection, the
receiver role performs no further proof writes. -/

public section
namespace EchoOT.NativeImplementation.Receiver

open LocalUC ReceiverMachine PackedInstance HonestSimulation NativeVirtualCoupling

section Typed

variable {K Q V SC : Type} (P : Real.Primitives K)
  (ρ : ReceiverMachine.Tape P SC) (z : P.Message) [DecidableEq Q]

theorem synchronize_after (G : ProofInterface.Tables K Q V) (x : RoleState P)
    (after : x.1.phase ≠ .addresses) :
    let (next,H,_) := (ReceiverMachine.sync P ρ z x.1).run G x.2
    H = G ∧ next.phase ≠ .addresses := by
  rw [sync_normalize P ρ z G x]
  refine ⟨rfl,?_⟩
  rcases normalize_shape P ρ z x with fixed | closed
  · simpa only [fixed] using after
  · rw [closed]
    intro h
    cases h

variable (S : ProofInterface.Scheme Q V (ProofInterface.Statement P) (ProofInterface.Witness P)
    P.Proof P.ProofCoins SC) [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge]

theorem deliver_after (G : ProofInterface.Tables K Q V) (x : RoleState P)
    (after : x.1.phase ≠ .addresses) (p : Real.FromReceiver P) :
    let (next,H,_) := (ReceiverMachine.deliver P S ρ z x.1 p).run G x.2
    H = G ∧ next.phase ≠ .addresses := by
  cases ph : x.1.phase with
  | addresses => exact False.elim (after ph)
  | closed => simp [ReceiverMachine.deliver,ph,ReceiverMachine.Program.run]
  | pending keys b =>
    cases p <;> simp [ReceiverMachine.deliver,ph,ReceiverMachine.abort,ReceiverMachine.Program.run]
  | echo keys =>
    cases p with
    | addresses t => simp [ReceiverMachine.deliver,ph,ReceiverMachine.abort,ReceiverMachine.Program.run]
    | echo e =>
      cases chosen : SplitEcho.extract (ρ.echoes false) (ρ.echoes true) e with
      | none => simp [ReceiverMachine.deliver,ph,chosen,ReceiverMachine.abort,ReceiverMachine.Program.run]
      | some b =>
        simp only [ReceiverMachine.deliver,ph,chosen,ReceiverMachine.Program.run]
        exact synchronize_after P ρ z G
          ({x.1 with phase := .pending keys b},(Ideal.inputStep 1 (.choose b) x.2).2)
          (by intro h; cases h)

theorem network_after (G : ProofInterface.Tables K Q V) (x : RoleState P)
    (after : x.1.phase ≠ .addresses) (q : Network.Query P) :
    let ((_,next),H,_) := (ReceiverMachine.netStep P S ρ z x.1 q).run G x.2
    H = G ∧ next.phase ≠ .addresses := by
  have sync := synchronize_after P ρ z G x after
  generalize h : (ReceiverMachine.sync P ρ z x.1).run G x.2 = acquired at sync
  obtain ⟨s,H,j⟩ := acquired
  obtain ⟨same,ready⟩ := sync
  subst H
  rw [ReceiverMachine.netStep,ReceiverMachine.Program.run_bind,h]
  cases q <;> dsimp only
  case readSender | readReceiver | injectSender | injectReceiver => exact ⟨rfl,ready⟩
  case deliverToReceiver => cases s.fromSender[s.nextToReceiver]? <;> exact ⟨rfl,ready⟩
  case deliverToSender =>
    cases h : s.fromReceiver[s.nextToSender]? with
    | none => exact ⟨rfl,ready⟩
    | some p =>
      rw [ReceiverMachine.Program.run_bind]
      let advanced := {s with nextToSender := s.nextToSender+1}
      have delivery := deliver_after P ρ z S G (advanced,j) ready p
      generalize (ReceiverMachine.deliver P S ρ z advanced p).run G j = result at delivery ⊢
      obtain ⟨state,H,i⟩ := result
      exact delivery

end Typed

section Packed

attribute [local instance] Parameters.prime
variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, DecidableEq (Q j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : PackedInstance.Ports p B D) (i : ℕ) (pub : p.Matrix i)
  (ρ : ReceiverMachine.Tape (primitives p B i pub) (SC i))

local notation "I" => instanceAt p B D ports
local notation "P" => primitives p B i pub
local notation "T" => Macro p B i pub
local notation "M" => macroEndpoint p B D ports i pub
local notation "VStep" => virtualStepper p B D ports i pub ρ
local notation "word" => Instance.publicWord I i {1} pub

@[expose] noncomputable def fixedEndpoint (G : ProofInterface.Tables (p.Keys i) (Q i) (V i)) : Endpoint D.oracle i T :=
  withRoute (ReceiverAfterChallenge.endpoint I i pub) (postRoute P ρ (fun _ => false) (B.proofSystem i pub) G)

theorem macro_after_side (s : Cursor D.oracle i T) (after : s.endpoint.1.phase ≠ .addresses) (act : SideAction) :
    let N := fixedEndpoint p B D ports i pub ρ (D.tables i s.table)
    let next := macroSide p B D ports i pub ρ s act
    next = sideStep N s act ∧ next.table = s.table ∧ next.endpoint.1.phase ≠ .addresses := by
  cases act with
  | schedule w =>
    cases decoded : ((I).realQuery i pub).decode w with
    | none =>
      simp only [macroSide,decoded,fixedEndpoint,withRoute,ReceiverAfterChallenge.endpoint,sideStep,acknowledge]
      exact ⟨trivial,trivial,after⟩
    | some q =>
      have effect := network_after P ρ (fun _ => false) (B.proofSystem i pub) (D.tables i s.table) s.endpoint after q
      simp only [macroSide,decoded,macroNetwork,fixedEndpoint,withRoute,
        ReceiverAfterChallenge.endpoint,sideStep,call,postRoute,acknowledge,encodeReply]
      generalize h : (ReceiverMachine.netStep P (B.proofSystem i pub) ρ (fun _ => false) s.endpoint.1 q).run
        (D.tables i s.table) s.endpoint.2 = result at effect ⊢
      obtain ⟨⟨reply,state⟩,G,ideal⟩ := result
      obtain ⟨same,ready⟩ := effect
      change G = D.tables i s.table at same
      rw [same,Equiv.symm_apply_apply]
      exact ⟨rfl,rfl,ready⟩
  | party j w =>
    cases h : ((I).partyInput i pub).decode w <;>
      simp only [macroSide,macroEndpoint,fixedEndpoint,sideStep,routeWord,withRoute,
        ReceiverAfterChallenge.endpoint,h,call,postRoute,acknowledge,encodeReply] <;>
      exact ⟨trivial,trivial,after⟩
  | _ => exact ⟨rfl,rfl,after⟩

theorem macro_after_env (G : ProofInterface.Tables (p.Keys i) (Q i) (V i)) (s : Cursor D.oracle i T)
    (after : s.endpoint.1.phase ≠ .addresses) (act : EnvAction) :
    envStep M s act = envStep (fixedEndpoint p B D ports i pub ρ G) s act ∧
      match envStep M s act with
      | .done _ => True
      | .resume next => next.table = s.table ∧ next.endpoint.1.phase ≠ .addresses := by
  cases act with
  | party j w =>
    cases h : ((I).partyInput i pub).decode w <;>
      simp only [envStep,routeWord,macroEndpoint,fixedEndpoint,withRoute,ReceiverAfterChallenge.endpoint,
        h,call,postRoute,acknowledge,encodeReply] <;>
      fin_cases j <;> exact ⟨trivial,trivial,after⟩
  | output b => exact ⟨rfl,trivial⟩
  | _ => exact ⟨rfl,rfl,after⟩

variable (Z A : Controller D.oracle) {R : Type} [Fintype R]

theorem virtual_after_accept (s : Cursor D.oracle i T) (after : s.endpoint.1.phase ≠ .addresses)
    (v : EuclideanSpace ℂ (Joint Z A i R)) :
    virtualAccept Z A M VStep word s v =
      accept Z A (fixedEndpoint p B D ports i pub ρ (D.tables i s.table)) word s v := by
  let N := fixedEndpoint p B D ports i pub ρ (D.tables i s.table)
  cases owner : s.next with
  | environment =>
    rw [virtual_environment Z A M VStep word s v owner,accept_environment Z A N word s v owner]
    by_cases empty : s.envLeft = 0
    · simp [empty]
    · simp only [empty,↓reduceIte]
      apply Finset.sum_congr rfl
      intro o _
      let act := EnvAction.decode (List.ofFn o)
      let ψ := envBranch Z A (Z.read i (frame word s.mail)) s.table o v
      obtain ⟨equal,stable⟩ := macro_after_env p B D ports i pub ρ (D.tables i s.table) s after act
      have agrees : envStep M s (EnvAction.decode (List.ofFn o)) =
          envStep N s (EnvAction.decode (List.ofFn o)) := equal
      rw [← agrees]
      cases h : envStep M s (EnvAction.decode (List.ofFn o)) with
      | done b => rfl
      | resume t =>
        have keep : t.table = s.table ∧ t.endpoint.1.phase ≠ .addresses := by
          dsimp only [act] at stable
          rwa [h] at stable
        have shrinks := envStep_rank M s act owner empty h
        have ok := virtual_after_accept t keep.2 ψ
        rw [keep.1] at ok
        exact ok
  | side =>
    rw [virtual_side Z A M VStep word s v owner,accept_side Z A N word s v owner]
    by_cases empty : s.sideLeft = 0
    · simp only [empty,↓reduceIte]
      have shrinks : (HonestSimulation.Role.exitSide s).rank < s.rank := by simp [Cursor.rank,owner]
      simpa only [HonestSimulation.Role.exitSide,empty] using
        virtual_after_accept (HonestSimulation.Role.exitSide s) after v
    · simp only [empty,↓reduceIte]
      apply Finset.sum_congr rfl
      intro o _
      let act := SideAction.decode (List.ofFn o)
      let ψ := sideBranch Z A (A.read i (frame word s.mail)) s.table o v
      obtain ⟨equal,table,next⟩ := macro_after_side p B D ports i pub ρ s after act
      let t := macroSide p B D ports i pub ρ s act
      have shrinks := macroSide_rank p B D ports i pub ρ s act owner empty
      change virtualAccept Z A M VStep word t ψ = accept Z A N word (sideStep N s act) ψ
      have result := virtual_after_accept t next ψ
      rw [show t.table = s.table from table] at result
      exact result.trans (congrArg (fun u => accept Z A N word u ψ) equal)
termination_by s.rank

end Packed
end EchoOT.NativeImplementation.Receiver
