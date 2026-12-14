module

public import EchoOT.NativeSenderIdealReplay
public import EchoOT.HonestSimulationRoleCoupling
import all EchoOT.Execution
import all EchoOT.SenderMachine
import all EchoOT.PackedInstance
import all EchoOT.NativeSenderReceiptNative
import all EchoOT.NativeSenderReceipt
import all EchoOT.ReceiverBeforeFlight
import all EchoOT.NativeSenderIdealPorts
import all EchoOT.NativeSenderIdealReplay
import all EchoOT.Ideal
import all EchoOT.SenderLWE
import all EchoOT.SenderProgramming
import all EchoOT.LocalUC

/-! Run the wrapped actor's logical native cursor against the extracted endpoint. -/

public section

namespace EchoOT.NativeSenderIdealReplay

open LocalUC NativeReplay HonestSimulation PackedInstance NativeSenderChoicePacked
open ProofInterface (Tables Scheme Statement Witness)
attribute [local instance] Parameters.prime

section Routes

variable {K Q V SC : Type} [AddCommGroup K] [DecidableEq K] [DecidableEq Q]
variable (P : Real.Primitives K) (tape : SenderMachine.Tape P)
variable (scheme : Scheme Q V (Statement P) (Witness P) P.Proof P.ProofCoins SC)
variable (H : Tables K Q V) (b : Bool)

abbrev Cmd (P : Real.Primitives K) := Execution.Command (Ideal.Input P.Message) (Network.Query P)

def shadowRoute (s : NativeSenderReceipt.St P) (cmd : Cmd P) :
    Execution.Reply (Ideal.Output P.Message) (Network.Reply P) × NativeSenderReceipt.St P :=
  Execution.route {0} NativeSenderReceipt.party
    (fun q s => extractedWire P tape scheme H b s q) s cmd

def roleRoute (x : RoleState P) (cmd : Cmd P) :
    Execution.Reply (Ideal.Output P.Message) (Network.Reply P) × RoleState P :=
  Execution.route {0}
    (fun j a x => if j = 0 then (none,(SenderMachine.corruptInput P x.1 a,x.2))
      else let (out,t) := Ideal.inputStep j a x.2; (out,(x.1,t)))
    (fun q x => let ((ans,t),_,j) := (SenderMachine.netStep P tape scheme.verify x.1 q).run H x.2
                (ans,(t,j)))
    x cmd

/-- Both routes agree on the commands exposed to the wrapped controller
and environment, including role checks on party commands. -/
theorem route_related (s : NativeSenderReceipt.St P) (x : RoleState P) (rel : Related P tape b s x)
    (cmd : Cmd P) :
    let (a,t) := shadowRoute P tape scheme H b s cmd
    let (reply,y) := roleRoute P tape scheme H x cmd
    reply = a ∧ Related P tape b t y := by
  cases cmd with
  | honestParty j q =>
    fin_cases j
    · simpa [shadowRoute,roleRoute,Execution.route] using rel
    · simpa [shadowRoute,roleRoute,Execution.route] using party_receiver P tape s x b rel q
  | corruptParty j q =>
    fin_cases j
    · have routed := party_sender P tape s x b rel q
      have empty : (NativeSenderReceipt.party 0 q s).1 = none := by
        cases q <;> simp [NativeSenderReceipt.party]
      simp [shadowRoute,roleRoute,Execution.route,empty]
      exact routed
    · simpa [shadowRoute,roleRoute,Execution.route] using rel
  | network q =>
    have routed := net P tape scheme H b s x rel q
    exact ⟨congrArg Execution.Reply.network routed.1,routed.2.2⟩

structure Coupled (P : Real.Primitives K) (tape : SenderMachine.Tape P) (b : Bool) where
  shadow : NativeSenderReceipt.St P
  role : RoleState P
  related : Related P tape b shadow role

def coupledRoute (x : Coupled P tape b) (cmd : Cmd P) :
    Execution.Reply (Ideal.Output P.Message) (Network.Reply P) × Coupled P tape b :=
  let shadow := shadowRoute P tape scheme H b x.shadow cmd
  let role := roleRoute P tape scheme H x.role cmd
  (shadow.1,⟨shadow.2,role.2,(route_related P tape scheme H b x.shadow x.role x.related cmd).2⟩)

end Routes

section Packed

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
variable (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
variable (ports : Ports p B D) (i : ℕ) (A : p.Matrix i)

local notation "I" => Instance p B D ports
local notation "P" => primitives p B i A

variable (simTape : SenderMachine.Tape (primitives p B i A)) (G : D.oracle.Table i) (b : Bool)

noncomputable def extractedEndpoint : Endpoint D.oracle i (NativeSenderReceipt.St P) :=
  withRoute (NativeSenderReceipt.endpoint I i A)
    (shadowRoute P simTape (B.proofSystem i A) (D.tables i G) b)

noncomputable def roleEndpoint : Endpoint D.oracle i (RoleState P) :=
  withRoute (NativeSenderReceipt.endpoint I i A)
    (roleRoute P simTape (B.proofSystem i A) (D.tables i G))

set_option backward.isDefEq.respectTransparency false in
/-- The whole logical native cursor resumes with the same table, clocks,
mailbox and entangled workspace on the extracted and ideal port routes. -/
theorem role_accept (Z Adv : Controller D.oracle) {R : Type} [Fintype R]
    (s : Cursor D.oracle i (Coupled P simTape b)) (v : World Z Adv (R := R) i) :
    LocalUC.accept Z Adv (extractedEndpoint p B D ports i A simTape G b) ((I).publicWord i {0} A)
        (cursorMap Coupled.shadow s) v =
      LocalUC.accept Z Adv (roleEndpoint p B D ports i A simTape G) ((I).publicWord i {0} A)
        (cursorMap Coupled.role s) v := by
  let M := extractedEndpoint p B D ports i A simTape G b
  let N := roleEndpoint p B D ports i A simTape G
  let route : Route (U := Coupled P simTape b) M := coupledRoute P simTape (B.proofSystem i A) (D.tables i G) b
  have shadow : ∀ x q, M.route (Coupled.shadow x) q = Prod.map id Coupled.shadow (route x q) := by
    intro x q
    rfl
  have actual : ∀ x q, N.route (Coupled.role x) q = Prod.map id Coupled.role (route x q) := by
    intro x q
    have h := (route_related P simTape (B.proofSystem i A) (D.tables i G) b x.shadow x.role x.related q).1
    change (roleRoute P simTape (B.proofSystem i A) (D.tables i G) x.role q).1 =
      (shadowRoute P simTape (B.proofSystem i A) (D.tables i G) b x.shadow q).1 at h
    exact Prod.ext h rfl
  exact (accept_map M route Coupled.shadow shadow Z Adv _ s v).trans
    (accept_map N route Coupled.role actual Z Adv _ s v).symm

set_option backward.isDefEq.respectTransparency false in
/-- Apply the real network codec to the wrapped actor's outgoing command.
The live ideal port driver preserves the full dependent table and records
exactly the role state of the extracted cursor. -/
theorem physical_network (s : NativeSenderReceipt.St P) (sim : SenderMachine.State P)
    (cursor : NativeSenderIdealPorts.Live D i I A) (h : Related P simTape b s (sim,cursor.endpoint))
    (q : Network.Query P) :
    let driver := NativeSenderIdealRole.dispatch p B D ports i A simTape sim
      (.command (.schedule (((I).realQuery i A).encode q)))
    let (res,out) := driver.run ((I).ideal i {0} A) cursor
    let (answer,t) := extractedWire P simTape (B.proofSystem i A) (D.tables i cursor.table) b s q
    res.2 = .wrapped (.reply (true :: ((I).realReply i A).encode answer)) ∧
      out.table = cursor.table ∧ Related P simTape b t (res.1,out.endpoint) := by
  have physical := NativeSenderIdealRole.dispatch_schedule p B D ports i A simTape sim q cursor
  have logical := net P simTape (B.proofSystem i A) (D.tables i cursor.table) b s (sim,cursor.endpoint) h q
  dsimp only at physical logical ⊢
  rw [physical.1,physical.2.2,logical.1]
  exact ⟨rfl,(D.tables i).injective (physical.2.1.trans logical.2.1),logical.2.2⟩

def beforeState (s : SenderBeforeChoice.St P) : SenderMachine.State P where
  fromSender := s.outgoing.map SenderBeforeChoice.unpack
  senderAborted := s.aborted

def labelledTape (ρ : Real.Branches (Real.ReceiverTape P)) : SenderMachine.Tape P where
  addresses := fun j => (ρ j).opposite
  secret := fun j => (ρ j).secret
  error := fun j => (ρ j).error

def labelledSeeds (ρ : Real.Branches (Real.ReceiverTape P)) :
    Real.Branches (SenderLWE.Seed (p.q i) (p.rows i) (p.dim i)) :=
  fun j => receiverSeed p B i A (ρ j)

set_option backward.isDefEq.respectTransparency false in
/-- The first post-choice private status read and the two writes enter the
same coupled receipt state as a distinct labelled flight. -/
theorem first_handoff (s : SenderBeforeChoice.St P)
    (ρ : Real.Branches (Real.ReceiverTape P)) (cursor : NativeSenderIdealPorts.Live D i I A)
    (received : cursor.endpoint = chosen P b) (different : (ρ false).opposite ≠ (ρ true).opposite) :
    let tape := labelledTape p B i A ρ
    let seeds := labelledSeeds p B i A ρ
    let program := NativeSenderIdealPorts.firstSync p B D ports i A tape (beforeState p B i A s)
    let (sim,out) := program.run ((I).ideal i {0} A) cursor
    let start := NativeSenderReceipt.first s (SenderLWE.labelledAddresses seeds)
    D.tables i out.table = SenderLWE.labelledUpdate A (D.tables i cursor.table) seeds ∧
      Related P tape b start (sim,out.endpoint) := by
  let pTape := labelledTape p B i A ρ
  let seeds := labelledSeeds p B i A ρ
  have ready : cursor.endpoint.choice.isSome := by rw [received]; rfl
  have installed := NativeSenderIdealPorts.ready_handoff p B D ports i A pTape (beforeState p B i A s)
    cursor rfl ready seeds rfl (fun _ => rfl) different
  unfold NativeSenderIdealPorts.project at installed
  have hState := congrArg Prod.fst installed
  have hTable := congrArg (fun x => x.2.1) installed
  have hPort := congrArg (fun x => x.2.2) installed
  dsimp only at hState hTable hPort ⊢
  refine ⟨hTable,?_⟩
  rw [hState,hPort,received]
  have addresses : SenderLWE.labelledAddresses seeds = pTape.addresses := rfl
  change Related P pTape b (NativeSenderReceipt.first s (SenderLWE.labelledAddresses seeds)) _
  rw [addresses]
  simpa [NativeSenderReceipt.first,shadowState,beforeState,ReceiverBeforeFlight.unpack] using
    first_related P pTape s b

end Packed

end EchoOT.NativeSenderIdealReplay
