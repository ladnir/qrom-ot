module

public import EchoOT.ReceiverSwitch
public import EchoOT.AdaptiveProof
import all EchoOT.ReceiverSwitch
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Uniform

/-! At the unmasked split endpoint the analysis index only relabels the two
independent echo tapes. Payload coins can be sampled before either actor runs. -/

public section
namespace EchoOT.NativeImplementation.Receiver

open ReceiverSwitch
open ReceiverPrefix (Setup Key)
open ProofInterface (average average_const Tables)
open Cslib.Probability.PMF
open scoped BigOperators Classical

variable {q N n m ℓ g width : ℕ} [Fact q.Prime]
  {Q V Z E L T Proof PC SC : Type} [Fintype Q] [Fintype Z] [Fintype E] [Fintype L] [Fintype T]
  (replay : EchoReplay q N n m ℓ g width Q Z E L T Proof)
  (A : Setup q N n) (D : ZMod q) (keys : Real.Branches (Key q N))
  (G : Address q N Q → BitVec width) (packet : Packet q n m g Proof)

local notation "Pay" => Real.Branches (ReceiverSwitch.Coins N ℓ g)

@[expose] noncomputable def afterEchoFixed (e : E) (choice : Option Bool) (y : Pay)
    (ψ : Wires q N Q Z width) : ℝ :=
  match choice with
  | none => replay.finish G packet e none (replay.failedEchoNotice e) ψ
  | some b => ∑ l : L,
    let next := MeasuredQueries.branch G ψ (replay.offers packet e) l
    match replay.offer l with
    | none => replay.finish G packet e (some l) (replay.missingOffer l).notice next
    | some inputs =>
      replay.finish G packet e (some l) (.sent (fun j => PackedRegev.encrypt A D (keys j) g
        (payloadMessages .split b 0 inputs j) (y j))) next

theorem afterEcho_average (e : E) (h : Bool) (choice : Option Bool) (ψ : Wires q N Q Z width) :
    replay.afterEcho A D keys .split h false G packet e choice ψ =
      average (uniformOfFintype Pay) (fun y => afterEchoFixed replay A D keys G packet e choice y ψ) := by
  cases choice with
  | none => simp [Replay.afterEcho,afterEchoFixed,average_const]
  | some b =>
    simp only [Replay.afterEcho,afterEchoFixed,AdaptiveProof.average_sum]
    apply Finset.sum_congr rfl
    intro l _
    cases replay.offer l with
    | none => simp [average_const]
    | some inputs =>
      dsimp only
      rw [pairLaw_unmasked,AdaptiveProof.average_map]

private theorem branch_at_zero {X M U : Type} [Fintype X] [Fintype M] [Fintype U] {w : ℕ}
    (p : MeasuredQueries.Schedule X w M U) (table : X → BitVec w) (u : U) :
    MeasuredQueries.branch table 0 p u = 0 := by
  induction p with
  | start => cases u; rfl
  | localStep _ _ ih | slot _ _ _ ih =>
    obtain ⟨u,b⟩ := u
    simp only [MeasuredQueries.branch,ih,map_zero]

theorem replay_finish_zero (e : E) (l : Option L) (out : PayloadNotice (Cipher q n ℓ g)) :
    replay.finish G packet e l out 0 = 0 := by
  have h := Replay.finish_bounds replay G packet e l out 0
  exact le_antisymm (h.2.trans (by simp)) h.1

theorem afterEchoFixed_zero (e : E) (choice : Option Bool) (y : Pay) :
    afterEchoFixed replay A D keys G packet e choice y 0 = 0 := by
  cases choice with
  | none => exact replay_finish_zero replay G packet e _ _
  | some b =>
    simp only [afterEchoFixed,branch_at_zero]
    apply Finset.sum_eq_zero
    intro l _
    cases replay.offer l <;> apply replay_finish_zero

variable [DecidableEq Q]
  (S : ProofInterface.Scheme Q V (Statement q N n m g) (Bits m × Real.Branches (ReceiverSwitch.Coins N m g))
    Proof PC SC)
  (mrCode : Key q N ↪ BitVec width) (proofCode : V ↪ BitVec width)
  (H : Tables (Key q N) Q V) (t : Real.Branches (Key q N))

@[expose] noncomputable def afterPacketFixed (echoes : Real.Branches (Bits m))
    (cipher : Real.Branches (Cipher q n m g)) (proof : SC) (y : Pay) (ψ : Wires q N Q Z width) : ℝ :=
  let (packet,G) := simulatePacket S H t cipher proof
  let enc := G.encode mrCode proofCode
  let keys := ReceiverPrefix.reconstructedKeys H.1 t
  ∑ e, afterEchoFixed replay A D keys enc packet e
    ((replay.echo e).bind (SplitEcho.extract (echoes false) (echoes true))) y
    (MeasuredQueries.branch enc ψ (replay.echoes packet) e)

theorem afterPacket_average (visible hidden : Bits m) (h : Bool)
    (cipher : Real.Branches (Cipher q n m g)) (proof : SC) (ψ : Wires q N Q Z width) :
    afterPacket replay S mrCode proofCode A D H t h ψ .split false visible hidden cipher proof =
      average (uniformOfFintype Pay) (fun y => afterPacketFixed replay A D S mrCode proofCode H t
        (branchValue h visible hidden) cipher proof y ψ) := by
  unfold afterPacket afterPacketFixed
  obtain ⟨packet,G⟩ := simulatePacket S H t cipher proof
  simp only [AdaptiveProof.average_sum]
  apply Finset.sum_congr rfl
  intro e _
  have echo : echoChoice .split h visible hidden (replay.echo e) =
      (replay.echo e).bind (SplitEcho.extract (branchValue h visible hidden false)
        (branchValue h visible hidden true)) := by
    cases replay.echo e <;> rfl
  rw [echo]
  exact afterEcho_average replay A D _ _ _ e h _ _

variable [Fintype SC]

/-- The split continuation uses one independent tape of labelled echoes,
one challenge coin pair, one proof tape, and one payload coin pair. -/
theorem split_run_average (h : Bool) (ψ : Wires q N Q Z width) :
    run replay S mrCode proofCode A D H t h ψ .split false false =
      average (uniformOfFintype (Real.Branches (Bits m))) fun echoes =>
        average (uniformOfFintype (Real.Branches (ReceiverSwitch.Coins N m g))) fun challenge =>
          average S.simTape fun proof =>
            average (uniformOfFintype Pay) fun payload =>
              let c := fun j => PackedRegev.encrypt A D (ReceiverPrefix.reconstructedKeys H.1 t j)
                g (echoes j) (challenge j)
              afterPacketFixed replay A D S mrCode proofCode H t echoes c proof payload ψ := by
  rw [show uniformOfFintype (Real.Branches (Bits m)) =
      (uniformOfFintype (Bits m × Bits m)).map (branchValuesEquiv (Bits m) h)
      from (uniformOfFintype_map_equiv _).symm,AdaptiveProof.average_map]
  rw [show uniformOfFintype (Bits m × Bits m) =
      (uniformOfFintype (Bits m)).bind (fun visible =>
        (uniformOfFintype (Bits m)).map (visible, ·)) from (uniformOfFintype_prod _ _).symm]
  simp only [AdaptiveProof.average_bind,AdaptiveProof.average_map,branchValuesEquiv,Equiv.coe_fn_mk,run]
  apply congrArg (average (uniformOfFintype (Bits m)))
  funext visible
  apply congrArg (average (uniformOfFintype (Bits m)))
  funext hidden
  rw [challengeMessages,pairLaw_unmasked,AdaptiveProof.average_map]
  apply congrArg (average (uniformOfFintype (Real.Branches (ReceiverSwitch.Coins N m g))))
  funext challenge
  apply congrArg (average S.simTape)
  funext proof
  exact afterPacket_average replay A D S mrCode proofCode H t visible hidden h _ proof ψ

end EchoOT.NativeImplementation.Receiver
