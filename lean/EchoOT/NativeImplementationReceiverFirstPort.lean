module

public import EchoOT.NativeImplementationReceiverStart
public import EchoOT.NativeImplementationReceiverRole
import all EchoOT.NativeReceiverStart
import all EchoOT.LocalUC

/-! The first address delivery in the native simulator has the same installed
proof table as the unmasked split replay. The proof ports charge their native
activations during the measured address command. -/

public section
namespace EchoOT.NativeImplementation.Receiver

open LocalUC ReceiverMachine PackedInstance NativeReplayScheduler
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, DecidableEq (Q j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : PackedInstance.Ports p B D)
  {codes : ProofInterface.Codecs p.Matrix Q V (PackedReceiverPorts.Stmt p)
    (PackedReceiverPorts.Witness p) Proof PC SC} {proverError simError : ℕ → NNReal}
  (eff : ProofInterface.Efficient codes B.proofSystem proverError simError)
  (i : ℕ) (pub : p.Matrix i)

local notation "I" => instanceAt p B D ports
local notation "P" => primitives p B i pub

noncomputable def installedProof (tape : ReceiverMachine.Tape (primitives p B i pub) (SC i))
    (H : D.oracle.Table i) (t : Real.Branches (p.Keys i)) :=
  addressProof P (B.proofSystem i pub) tape (D.tables i H) t

theorem packed_first_port (tape : ReceiverMachine.Tape (primitives p B i pub) (SC i))
    (s : Snapshot (ReceiverBeforeFlight.Short (instanceAt p B D ports) i pub))
    (x : ReceiverMachine.State (primitives p B i pub))
    (live : Ports.Live D i (instanceAt p B D ports) pub)
    (t : Real.Branches (p.Keys i)) (distinct : t false ≠ t true)
    (waiting : s.endpoint.phase = .waiting (NativeReceiverStart.pendingOffer I i pub s.endpoint))
    (queued : s.endpoint.incoming[s.endpoint.nextSender]? = some (.inl t))
    (related : BeforeRelated P s.endpoint (x,live.endpoint))
    (enough : eff.simulate.actions i + 5 ≤ live.sideLeft) :
    let G := D.tables i live.table
    let proof := installedProof p B D i pub tape live.table t
    let result := (packedDispatch p B D ports i pub tape x
      (.schedule (((I).realQuery i pub).encode .deliverToSender))).run ((I).ideal i {1} pub) live
    result.1.2 = .wrapped (.reply (true :: ((I).realReply i pub).encode .ok)) ∧
      result.2.table = (D.tables i).symm proof.2 ∧
      Related P (addressKeys G t)
        (NativeReceiverStart.post I i pub s t (addressCipher P tape G t) proof.1).endpoint
        (result.1.1,result.2.endpoint) ∧
      result.2.next = live.next ∧ result.2.envLeft = live.envLeft ∧
      live.sideLeft ≤ result.2.sideLeft + (eff.simulate.actions i + 5) := by
  have packet := first_address P (B.proofSystem i pub) tape (fun _ => false)
    (D.tables i live.table) t s.endpoint (x,live.endpoint) _ related waiting queued distinct
  have actual := PackedReceiverPorts.request p B D ports eff i pub tape x .deliverToSender live enough
  have clock := packedSchedule p B D ports eff i pub tape x .deliverToSender live enough
  dsimp only at packet actual clock ⊢
  generalize ran : Ports.run D i I pub live
    (ReceiverMachine.netStep P (B.proofSystem i pub) tape (fun _ => false) x .deliverToSender) = out
    at actual clock
  obtain ⟨⟨answer,next⟩,resumed⟩ := out
  generalize semantic : (ReceiverMachine.netStep P (B.proofSystem i pub) tape (fun _ => false) x
    .deliverToSender).run (D.tables i live.table) live.endpoint = witness at actual packet
  obtain ⟨⟨reply,state⟩,table,ideal⟩ := witness
  rcases actual with ⟨same,_,owner,envClock,sideClock⟩
  rcases clock with ⟨programmed,_⟩
  obtain ⟨good,published,matchState⟩ := packet
  erw [semantic] at good published matchState
  injection same with pair tails
  injection pair with outcome continuation
  injection tails with liveTable idealState
  erw [programmed]
  refine ⟨by rw [outcome,good]; rfl,(D.tables i).injective ?_,?_,owner,envClock,sideClock⟩
  · unfold installedProof
    simpa only [Equiv.apply_symm_apply] using liveTable.trans published
  · change resumed.endpoint = ideal at idealState
    dsimp only [NativeReceiverStart.post,installedProof]
    erw [continuation,idealState]
    exact matchState

end EchoOT.NativeImplementation.Receiver
