module

public import EchoOT.NativeImplementationReceiverFirstPort
public import EchoOT.NativeVirtualCoupling
import all EchoOT.LocalUC
import all EchoOT.ReceiverAfterChallengeNative

/-! One measured network request installs the actual proof table before the next query. -/

public section
namespace EchoOT.NativeImplementation.Receiver

open LocalUC ReceiverMachine PackedInstance HonestSimulation
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, DecidableEq (Q j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : PackedInstance.Ports p B D) (i : ℕ) (pub : p.Matrix i)

local notation "I" => instanceAt p B D ports
local notation "P" => primitives p B i pub
abbrev Macro := RoleState P

@[expose] noncomputable def macroEndpoint : Endpoint D.oracle i (Macro p B i pub) :=
  withRoute (ReceiverAfterChallenge.endpoint I i pub) (fun x => fun
    | .honestParty j cmd => (.party none, if j = 0 then senderInput P x cmd else x)
    | _ => (.party none,x))

variable (tape : ReceiverMachine.Tape (primitives p B i pub) (SC i))

@[expose] noncomputable def macroNetwork (s : Cursor D.oracle i (Macro p B i pub))
    (q : Network.Query P) : Cursor D.oracle i (Macro p B i pub) :=
  let ((answer,next),G,ideal) := (ReceiverMachine.netStep P (B.proofSystem i pub) tape (fun _ => false)
    s.endpoint.1 q).run (D.tables i s.table) s.endpoint.2
  ⟨(next,ideal),(D.tables i).symm G,s.next,
    .reply (true :: ((I).realReply i pub).encode answer),s.envLeft,s.sideLeft-1⟩

@[expose] noncomputable def macroSide (s : Cursor D.oracle i (Macro p B i pub)) :
    SideAction → Cursor D.oracle i (Macro p B i pub)
  | .schedule w =>
    match ((I).realQuery i pub).decode w with
    | none => sideStep (macroEndpoint p B D ports i pub) s .invalid
    | some q => macroNetwork p B D ports i pub tape s q
  | a => sideStep (macroEndpoint p B D ports i pub) s a

theorem macroSide_rank (s : Cursor D.oracle i (Macro p B i pub)) (a : SideAction)
    (owner : s.next = .side) (clock : s.sideLeft ≠ 0) :
    (macroSide p B D ports i pub tape s a).rank < s.rank := by
  cases a with
  | schedule w =>
    simp only [macroSide]
    split
    · exact sideStep_rank (macroEndpoint p B D ports i pub) s .invalid owner clock
    · unfold macroNetwork
      split
      simp only [Cursor.rank,owner,ite_true]
      omega
  | _ => exact sideStep_rank (macroEndpoint p B D ports i pub) s _ owner clock

@[expose] noncomputable def virtualStepper : NativeVirtualCoupling.VirtualStepper D.oracle i (Macro p B i pub) :=
  ⟨macroSide p B D ports i pub tape,macroSide_rank p B D ports i pub tape⟩

variable {codes : ProofInterface.Codecs p.Matrix Q V (PackedReceiverPorts.Stmt p)
    (PackedReceiverPorts.Witness p) Proof PC SC} {proverError simError : ℕ → NNReal}
  (eff : ProofInterface.Efficient codes B.proofSystem proverError simError)

/-- The native ideal driver and the virtual atomic command agree on the whole
live table, state, and wrapped mailbox at the next actor boundary. -/
theorem macroNetwork_port (s : Cursor D.oracle i (Macro p B i pub)) (q : Network.Query P)
    (live : ReceiverMachine.Ports.Live D i (instanceAt p B D ports) pub)
    (table : live.table = s.table) (ideal : live.endpoint = s.endpoint.2)
    (enough : eff.simulate.actions i + 5 ≤ live.sideLeft) :
    let result := (packedDispatch p B D ports i pub tape s.endpoint.1
      (.schedule (((I).realQuery i pub).encode q))).run ((I).ideal i {1} pub) live
    let virtual := macroNetwork p B D ports i pub tape s q
    (result.1.1,result.2.endpoint) = virtual.endpoint ∧ result.2.table = virtual.table ∧
    result.1.2 = .wrapped virtual.mail ∧ result.2.next = live.next ∧ result.2.envLeft = live.envLeft ∧
    live.sideLeft ≤ result.2.sideLeft + (eff.simulate.actions i + 5) := by
  have actual := PackedReceiverPorts.request p B D ports eff i pub tape s.endpoint.1 q live enough
  have clock := packedSchedule p B D ports eff i pub tape s.endpoint.1 q live enough
  dsimp only at actual clock ⊢
  generalize ran : Ports.run D i I pub live (ReceiverMachine.netStep P (B.proofSystem i pub) tape
      (fun _ => false) s.endpoint.1 q) = out at actual clock
  obtain ⟨⟨answer,next⟩,resumed⟩ := out
  obtain ⟨programmed,_⟩ := clock
  obtain ⟨same,_,owner,envClock,sideClock⟩ := actual
  have effect : (ReceiverMachine.netStep P (B.proofSystem i pub) tape (fun _ => false) s.endpoint.1 q).run
      (D.tables i s.table) s.endpoint.2 = ((answer,next),D.tables i resumed.table,resumed.endpoint) := by
    rw [← table,← ideal]
    exact same.symm
  erw [programmed]
  unfold macroNetwork
  rw [effect]
  exact ⟨rfl,((D.tables i).symm_apply_apply _).symm,rfl,owner,envClock,sideClock⟩

end EchoOT.NativeImplementation.Receiver
