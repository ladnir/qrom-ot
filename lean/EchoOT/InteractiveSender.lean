module

public import EchoOT.InteractiveSimulator
public import EchoOT.NativeVirtualPrelude
public import EchoOT.NativeSenderIdealCursor
public import EchoOT.NativeExperimentLaw
import all EchoOT.SenderMachine
import all EchoOT.NativeSenderIdealReplay
import all EchoOT.NativeSenderIdealCursor
import all EchoOT.NativeSenderIdealPorts
import all EchoOT.NativeSenderIdealRole
import all EchoOT.PackedInstance
import all EchoOT.Ideal
import all EchoOT.LocalUC

/-! The corrupt-sender interactive arm runs one wrapped adversary against the ideal receiver ports. -/

public section
noncomputable section
namespace EchoOT.InteractiveSender

open LocalUC NativeReplay PackedInstance NativeSenderIdealReplay NativeVirtualCoupling NativeVirtualPrelude
open Cslib Cslib.Probability ProofInterface
open scoped Classical
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : Ports p B D) (i : ℕ) (A : p.Matrix i)

local notation "I" => instanceAt p B D ports
local notation "Pr" => primitives p B i A

abbrev State := RoleState Pr
abbrev Tape := Real.Branches (Real.ReceiverTape Pr)

local instance errorFinite : Fintype (p.Error i) := Fintype.ofFinite _

local instance receiverFinite : Fintype (Real.ReceiverTape Pr) := by
  let Bare := SenderLWE.Secret (p.q i) (p.dim i) × (Fin (p.rows i) → p.Error i) × p.Keys i
  exact Fintype.ofEquiv Bare
    ⟨fun ⟨s,e,a⟩ => ⟨s,e,a⟩,fun t => (t.secret,t.error,t.opposite),fun _ => rfl,fun _ => rfl⟩

noncomputable def draw : PMF (Tape p B i A) :=
  PMF.pi (fun _ : Bool => (receiverTape p B i A).eval)

def initial : State p B i A := ({},Ideal.initial (Pr).Message {0})

variable (tape : SenderMachine.Tape (primitives p B i A))

/-- Before a live wrapped turn, read only the ideal readiness and perform
the two legal private MR-domain writes, or the collision abort/release.
There is no honest payload input in the sender's private memory. -/
noncomputable def synchronize : BeforeSide D.oracle i (State p B i A) := fun s =>
  let (net,H,ideal) := (SenderMachine.sync (A := Q i) (V := V i) Pr tape s.endpoint.1).run
    (D.tables i s.table) s.endpoint.2
  ((net,ideal),(D.tables i).symm H)

theorem synchronize_ready (s : Cursor D.oracle i (State p B i A))
    (ready : s.endpoint.1.phase ≠ .waiting ∨ Ideal.readiness s.endpoint.2 = .waiting) :
    synchronize p B D i A tape s = (s.endpoint,s.table) := by
  rcases s with ⟨⟨net,ideal⟩,H,owner,mail,ze,ae⟩
  unfold synchronize
  cases h : net.phase <;> simp only [SenderMachine.sync,h,SenderMachine.Program.run,Equiv.symm_apply_apply]
  rcases ready with notWaiting | waiting
  · exact (notWaiting h).elim
  · simp only [Ideal.scheduleStep,waiting,SenderMachine.Program.run,Equiv.symm_apply_apply]

/-- The environment's endpoint exposes only its real party ingress and ideal
receiver output. The side operation reuses native framing and its current
proof table, and never permits a wrapped raw oracle-programming request. -/
noncomputable def side : VirtualStepper D.oracle i (State p B i A) where
  step s := sideStep (roleEndpoint p B D ports i A tape s.table) s
  rank s a := sideStep_rank (roleEndpoint p B D ports i A tape s.table) s a

/-- An honest party input changes only the ideal functionality state.
The sender's private state does not receive the choice or the poll input. -/
theorem honest_input_route (H : D.oracle.Table i) (s : State p B i A)
    (j : Fin 2) (a : Ideal.Input (primitives p B i A).Message) :
    roleRoute (primitives p B i A) tape (B.proofSystem i A) (D.tables i H) s (.honestParty j a) =
      if j = 0 then (.party none, s)
      else let out := Ideal.inputStep j a s.2
           (.party out.1, (s.1,out.2)) := by
  fin_cases j <;> simp [roleRoute,Execution.route]

theorem private_first_sync (s : NativeSenderIdealPorts.Live D i (I) A) (net : SenderMachine.State Pr) :
    let prog := SenderMachine.sync (A := Q i) (V := V i) Pr tape net
    NativeSenderIdealPorts.project D i (I) A
      ((NativeSenderIdealPorts.lower D i (I) A prog).run ((I).ideal i {0} A) s) =
        prog.run (D.tables i s.table) s.endpoint :=
  NativeSenderIdealPorts.lower_run D i (I) A s _

theorem private_network (s : NativeSenderIdealPorts.Live D i (I) A) (net : SenderMachine.State Pr)
    (q : Network.Query Pr) :
    let prog := SenderMachine.netStep (A := Q i) (V := V i) Pr tape (B.proofSystem i A).verify net q
    NativeSenderIdealPorts.project D i (I) A
      ((NativeSenderIdealPorts.lower D i (I) A prog).run ((I).ideal i {0} A) s) =
        prog.run (D.tables i s.table) s.endpoint :=
  NativeSenderIdealPorts.lower_run D i (I) A s _

noncomputable def arm : Interactive.Arm D.oracle i where
  State := State p B i A
  Tape := Tape p B i A
  finite := inferInstance
  draw := draw p B i A
  initial _ _ := initial p B i A
  endpoint H seeds := roleEndpoint p B D ports i A (labelledTape p B i A seeds) H
  side _ seeds := side p B D ports i A (labelledTape p B i A seeds)
  before _ seeds := synchronize p B D i A (labelledTape p B i A seeds)

end EchoOT.InteractiveSender
end
