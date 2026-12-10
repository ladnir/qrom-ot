module

public import EchoOT.NativeImplementationReceiverAfterPort
public import EchoOT.NativeImplementationReceiverEcho
import all EchoOT.NativeReceiverStart
import all EchoOT.NativeReceiverFlight
import all EchoOT.ReceiverAfterChallengeNative
import all EchoOT.NativeReplay
import all EchoOT.NativeReceiverPhases

/-! Install the fixed tape on a measured first flight and resume the two
native actors with the same branch state and program's live oracle table. -/

public section
namespace EchoOT.NativeImplementation.Receiver

open LocalUC PackedInstance ReceiverMachine NativeReplay NativeReplayScheduler HonestSimulation
open NativeVirtualCoupling ReceiverAfterChallenge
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
local notation "After" => ReceiverAfterChallenge.Short I i pub
local notation "Role" => Macro p B i pub
local notation "VStep" => virtualStepper p B D ports i pub ρ
local notation "M" => macroEndpoint p B D ports i pub
local notation "N" => ReceiverAfterChallenge.endpoint I i pub
local notation "word" => Instance.publicWord I i {1} pub
noncomputable local instance : AddCommGroup ((I).K i) := (I).group i

variable (Z A : Controller D.oracle) {R : Type} [Fintype R]

noncomputable def firstRead : Leaf D.oracle i Before → World Z A (R := R) i → ℝ
  | .pending s q, ψ =>
    match NativeReceiverFlight.packet I i pub (.pending (Snapshot.capture s) q) with
    | none => 0
    | some t =>
      if t false = t true then
        accept Z A N word ((NativeReceiverStart.aborted I i pub (Snapshot.capture s) t).restore s.table) ψ
      else
        let G := D.tables i s.table
        let c := addressCipher Prim ρ G t
        let proof := addressProof Prim (B.proofSystem i pub) ρ G t
        let after := (NativeReceiverStart.post I i pub (Snapshot.capture s) t c proof.1).restore
          ((D.tables i).symm proof.2)
        (NativeReplay.run Z A N word (shadowStop I i pub) (after.rank+1) after).score
          (echoRead I i pub ρ (fun _ => false) (addressKeys G t) Z A) ψ
  | .output b, ψ => if b then ‖ψ‖^2 else 0
  | .exhausted, _ => 0

theorem first_read_step (s : Cursor D.oracle i Before) (x : Role)
    (rel : BeforeRelated Prim s.endpoint x) (q : NativeReplay.Request) (t : Real.Branches (p.Keys i))
    (issued : NativeReceiverFlight.packet I i pub (.pending (Snapshot.capture s) q) = some t)
    (ψ : World Z A (R := R) i) :
    ∃ w, q = .side (.schedule w) ∧
      firstRead p B D ports i pub ρ Z A (.pending s q) ψ =
        virtualAccept Z A M VStep word ((VStep).step (cursorMap (fun _ => x) s) (.schedule w)) ψ := by
  obtain ⟨w,rfl,decode,waiting,queued⟩ := NativeReceiverStart.packet_data I i pub (Snapshot.capture s) q t issued
  refine ⟨w,rfl,?_⟩
  let G := D.tables i s.table
  let role := cursorMap (fun _ => x) s
  have native : (VStep).step role (.schedule w) = macroNetwork p B D ports i pub ρ role .deliverToSender := by
    change macroSide p B D ports i pub ρ role (.schedule w) = _
    simp only [macroSide,decode]
    rfl
  rw [native]
  let result := (ReceiverMachine.netStep Prim (B.proofSystem i pub) ρ (fun _ => false) x.1 .deliverToSender).run G x.2
  have cursor : macroNetwork p B D ports i pub ρ role .deliverToSender =
      ⟨(result.1.2,result.2.2),(D.tables i).symm result.2.1,s.next,
        .reply (true :: ((I).realReply i pub).encode result.1.1),s.envLeft,s.sideLeft-1⟩ := by
    unfold macroNetwork
    generalize (ReceiverMachine.netStep Prim (B.proofSystem i pub) ρ (fun _ => false) x.1 .deliverToSender).run G x.2 = result' at result ⊢
    obtain ⟨⟨answer,next⟩,table,ideal⟩ := result'
    rfl
  simp only [firstRead,issued]
  by_cases same : t false = t true
  · have actual := collision_address Prim (B.proofSystem i pub) ρ (fun _ => false) G t s.endpoint x _
      rel waiting queued same
    change result.1.1 = .ok ∧ result.2.1 = G ∧
      Related Prim t (NativeReceiverStart.aborted I i pub (Snapshot.capture s) t).endpoint
        (result.1.2,result.2.2) at actual
    obtain ⟨ok,table,after⟩ := actual
    let coupled : Cursor D.oracle i (ClosedCoupled Prim t) :=
      ⟨⟨⟨((NativeReceiverStart.aborted I i pub (Snapshot.capture s) t).endpoint,
        (result.1.2,result.2.2)),after⟩,rfl⟩,s.table,s.next,
        .reply (true :: ((I).realReply i pub).encode .ok),s.envLeft,s.sideLeft-1⟩
    have advanced : macroNetwork p B D ports i pub ρ role .deliverToSender =
        cursorMap (fun y : ClosedCoupled Prim t => y.1.1.2) coupled := by
      rw [cursor,ok,table]
      simp only [G,Equiv.symm_apply_apply]
      rfl
    erw [ite_eq_left same,advanced]
    have stable : (cursorMap (fun y : ClosedCoupled Prim t => y.1.1.2) coupled).endpoint.1.phase ≠ .addresses := by
      have phase := after.2
      change result.1.2.phase = .closed at phase
      rw [show (cursorMap (fun y : ClosedCoupled Prim t => y.1.1.2) coupled).endpoint.1.phase = result.1.2.phase from rfl,phase]
      intro h; cases h
    rw [virtual_after_accept p B D ports i pub ρ Z A _ stable ψ]
    exact closed_accept I i pub (B.proofSystem i pub) ρ (fun _ => false) G t Z A coupled ψ
  · have actual := first_address Prim (B.proofSystem i pub) ρ (fun _ => false) G t s.endpoint x _
      rel waiting queued same
    let proof := addressProof Prim (B.proofSystem i pub) ρ G t
    let post := NativeReceiverStart.post I i pub (Snapshot.capture s) t (addressCipher Prim ρ G t) proof.1
    change result.1.1 = .ok ∧ result.2.1 = proof.2 ∧
      Related Prim (addressKeys G t) post.endpoint (result.1.2,result.2.2) at actual
    obtain ⟨ok,table,after⟩ := actual
    let coupled : Cursor D.oracle i (EchoCoupled Prim (addressKeys G t)) :=
      ⟨⟨⟨(post.endpoint,(result.1.2,result.2.2)),after⟩,rfl⟩,(D.tables i).symm proof.2,s.next,
        .reply (true :: ((I).realReply i pub).encode .ok),s.envLeft,s.sideLeft-1⟩
    have advanced : macroNetwork p B D ports i pub ρ role .deliverToSender =
        cursorMap (EchoCoupled.role Prim (addressKeys G t)) coupled := by rw [cursor,ok,table]; rfl
    erw [ite_eq_right same,advanced]
    have stable : (cursorMap (EchoCoupled.role Prim (addressKeys G t)) coupled).endpoint.1.phase ≠ .addresses := by
      have phase := after.2.1
      change result.1.2.phase = .echo (addressKeys G t) at phase
      rw [show (cursorMap (EchoCoupled.role Prim (addressKeys G t)) coupled).endpoint.1.phase = result.1.2.phase from rfl,phase]
      intro h; cases h
    rw [virtual_after_accept p B D ports i pub ρ Z A _ stable ψ]
    have full := echo_scheduled_score I i pub (B.proofSystem i pub) ρ (fun _ => false) proof.2
      (addressKeys G t) Z A coupled (coupled.rank+1) (Nat.lt_succ_self coupled.rank) ψ
    have clean : D.tables i (cursorMap (EchoCoupled.role Prim (addressKeys G t)) coupled).table = proof.2 :=
      (D.tables i).apply_symm_apply _
    rw [clean]
    exact full

end EchoOT.NativeImplementation.Receiver
