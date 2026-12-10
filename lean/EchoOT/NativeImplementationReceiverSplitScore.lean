module

public import EchoOT.NativeImplementationReceiverFixedFold
public import EchoOT.NativeImplementationReceiverHistory
public import EchoOT.NativeReceiverGenuine
public import EchoOT.NativeReceiverSkip
public import EchoOT.HonestSimulationPacked
import all EchoOT.NativeReceiverHybrid
import all EchoOT.NativeImplementationReceiverCutScore
import all EchoOT.NativeImplementationReceiverStart
import all EchoOT.NativeImplementationReceiverTape
import all EchoOT.NativeReceiverStart
import all EchoOT.ReceiverSwitch
import all EchoOT.ProofInterface
import all EchoOT.NativeReceiverSkip
import all EchoOT.NativeReceiverReplay
import all EchoOT.NativeStage

/-! The unmasked packed split score is the average of the fixed native
receiver role, over its genuine independent private tape and shared setup. -/

public section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace EchoOT.NativeImplementation.Receiver

open LocalUC PackedInstance ReceiverMachine NativeReplayScheduler NativeReplayActors NativeReplayTimeline
open NativeReplay (World)
open NativeReplayFlatten NativeReceiverHybrid NativeReceiverSegments NativeVirtualCoupling ReceiverSwitch
open Cslib.Probability.PMF
open ProofInterface (average)
open scoped BigOperators Classical
attribute [local instance] Parameters.prime
attribute [local instance] HonestSimulation.Packed.tableFinite

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] [∀ j, Fintype (Q j)] [∀ j, DecidableEq (Q j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad) (ports : Ports p B D)
  (i : ℕ) (pub : p.Matrix i) (H : D.oracle.Table i)
variable {W : ℕ} {R : Type} [Fintype R] (fits : D.oracle.addressWidth i + D.oracle.answerWidth i ≤ W)
  (Z A : Controller D.oracle) (room : Room Z A i W) (j : ℕ)

local notation "I" => instanceAt p B D ports
local notation "Prim" => primitives p B i pub
local notation "Before" => ReceiverBeforeFlight.Short I i pub
local notation "After" => ReceiverAfterChallenge.Short I i pub
local notation "word" => Instance.publicWord I i {1} pub
local notation "memo" => environmentMemory fits Z A room.zMemory room.aMemory
local notation "plain" => NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory
local notation "addr" => (fun _ : Fin (D i).addressWidth => false)
local notation "prep" => NativeStage.prepare D i addr 0
local notation "cap" => NativeReceiverTwoKey.layers p D i Z A j
local notation "Hist" => History (LocalUC.Bits W) cap
local notation "ec" => Z.activations.eval i
local notation "sc" => A.activations.eval i
local notation "fuel" => (2*ec+sc+2)
local notation "seen" => observed (R := R) p B D ports i fits Z A room j pub
local notation "flight" => first (R := R) p B D ports i fits Z A room j pub
local notation "view" => replayAt (R := R) p B D ports i fits Z A room j pub
local notation "noSecond" => noProof (R := R) p B D ports i fits Z A room j pub
local notation "post" => NativeReceiverHybrid.post (R := R) p B D ports i fits Z A room j pub
local notation "d" => PackedRegev.scale (p.q i) (p.packing i)
local notation "mrCode" => NativeOracleSchedule.mr D i
local notation "proofCode" => NativeOracleSchedule.proof D i
local notation "Enc" => ProofInterface.Tables.encode (D.tables i H) mrCode proofCode
local notation "Psys" => B.proofSystem i pub
local notation "draw" => uniformOfFintype

variable (zc : ∀ w, (CircuitPort.Description Z.circuit i (Z.read i w)).instructions.length ≤ j)
  (ac : ∀ w, (CircuitPort.Description A.circuit i (A.read i w)).instructions.length ≤ j)

include zc ac in
theorem packed_fixed_packet (h : Hist) (s : Snapshot Before) (q : NativeReplay.Request)
    (sel : seen h = .pending s q) (t : Real.Branches (p.Keys i)) (hit : flight h = some t)
    (distinct : t false ≠ t true) (ρ : ReceiverMachine.Tape (primitives p B i pub) (SC i))
    (ψ : World Z A (R := R) i) :
    afterPacketFixed (view h) pub d Psys mrCode proofCode (D.tables i H) t ρ.echoes
        (addressCipher Prim ρ (D.tables i H) t) ρ.proofCoins ρ.payloadCoins (prep (memo ψ)) =
      firstRead p B D ports i pub ρ Z A ((Result.pending s q).restore H) ψ := by
  have issued : NativeReceiverFlight.packet I i pub (.pending s q) = some t := by
    unfold NativeReceiverHybrid.first at hit
    erw [sel] at hit
    exact hit
  let key := addressKeys (D.tables i H) t
  let c := addressCipher Prim ρ (D.tables i H) t
  let proof := addressProof Prim Psys ρ (D.tables i H) t
  let table := (D.tables i).symm proof.2
  let packet := (c,proof.1)
  let follow := NativeReceiverStart.post I i pub s t c proof.1
  have current : D.tables i table = proof.2 := (D.tables i).apply_symm_apply _
  have installed : simulatePacket Psys (D.tables i H) t c ρ.proofCoins = (packet,proof.2) := by
    have project (out : (Prim).Proof × ProofInterface.Tables (p.Keys i) (Q i) (V i)) :
        (match out with | (π,G) => ((c,π),G)) = ((c,out.1),out.2) := by cases out; rfl
    exact project proof
  have routed : post h packet = follow := by
    unfold NativeReceiverHybrid.post
    erw [sel,hit]
    rfl
  obtain ⟨left,right⟩ := NativeReceiverSkip.pending_clocks p B D ports i pub fits Z A room j h s q sel
  unfold afterPacketFixed
  erw [installed]
  have folded := fixed_echo_fold p B D ports i pub table ρ fits Z A room ec sc j (post h)
    zc ac packet key (memo ψ)
  rw [current] at folded
  have core : allowed .echo follow.endpoint.phase := rfl
  have echoScore := fixed_echo_score I i pub table ρ (fun _ => false) key fits Z A room ec sc follow core left
    ((Nat.sub_le _ _).trans right) ψ
  have enough : (follow.restore table).rank < fuel := by
    change 2 * s.envLeft + (s.sideLeft-1) + (if s.next = .side then 1 else 0) < fuel
    split <;> omega
  rw [replay_fuel_eq (R := R) Z A (ReceiverAfterChallenge.endpoint I i pub) word (shadowStop I i pub)
    fuel ((follow.restore table).rank+1) (follow.restore table) enough (Nat.lt_succ_self _)] at echoScore
  rw [NativeReceiverReplay.echoStage,routed] at folded
  have raw : firstRead p B D ports i pub ρ Z A ((Result.pending s q).restore H) ψ =
      (NativeReplay.run Z A (ReceiverAfterChallenge.endpoint I i pub) word (shadowStop I i pub)
        ((follow.restore table).rank+1) (follow.restore table)).score
        (echoRead I i pub ρ (fun _ => false) key Z A) ψ := by
    simp only [firstRead,Result.restore,Snapshot.capture,Snapshot.restore,issued]
    erw [ite_eq_right distinct]
    rfl
  rw [raw]
  exact folded.trans echoScore

variable [Fintype (SC i)]
variable (v : World Z A (R := R) i) (unit : ‖v‖ = 1)

noncomputable local instance packedTapeFinite : Fintype (ReceiverMachine.Tape (primitives p B i pub) (SC i)) :=
  Fintype.ofEquiv _
    ({ toFun := fun x : Real.Branches (primitives p B i pub).Challenge ×
          Real.Branches (primitives p B i pub).ChallengeCoins ×
          (SC i × Real.Branches (primitives p B i pub).MessageCoins) => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
       invFun := fun x => (x.echoes,x.challengeCoins,x.proofCoins,x.payloadCoins)
       left_inv := fun x => by rcases x with ⟨a,b,c,y⟩; rfl
       right_inv := fun x => by cases x; rfl } : _ ≃ ReceiverMachine.Tape (primitives p B i pub) (SC i))

local notation "preNow" => pre p B D ports i fits Z A room j v unit pub
local notation "branch" => ProofInterface.Prefix.branch preNow (D.tables i H)
local notation "incoming" => (fun h => plain (NativeStage.readback D i addr 0 (branch h)))
local notation "read" => firstRead p B D ports i pub
local notation "TapeLaw" => tapeLaw p B i pub

include zc ac in
theorem split_history_average (δ : ℚ) (h : Hist) :
    ReceiverSwitch.historyScore Psys preNow flight view noSecond pub d (D.tables i H) δ .split h =
      average TapeLaw (fun ρ => read ρ Z A ((seen h).restore H) (incoming h)) := by
  have prepared := NativeReceiverGenuine.memory_at p B D ports i pub H fits Z A room j zc ac v unit h
  have memory : prep (memo (incoming h)) = branch h := prepared
  let decline := (noSecond).accept Enc h none (branch h)
  have reject (ρ : ReceiverMachine.Tape Prim (SC i)) (reason :
      ∀ t, flight h = some t → t false = t true) :
      decline = read ρ Z A ((seen h).restore H) (incoming h) := by
    have skipped := NativeReceiverSkip.score p B D ports i pub H fits Z A room j zc ac h (memo (incoming h))
    have envBit : @NativeReceiverHybrid.decision After = NativeReceiverSegments.decision I i pub := by
      funext x
      rcases x with _ | (_ | _ | _) <;> rfl
    have sameTable : NativeOracleSchedule.native D i H = NativeReplaySignature.sessionTable D.oracle i H := rfl
    change (noSecond).accept Enc h none (branch h) = _
    rw [← memory,skipped,envBit,sameTable]
    unfold NativeReceiverHybrid.skipped
    cases observedAs : seen h with
    | exhausted => simp [Script.evaluate,NativeReceiverSegments.decision,Result.restore,firstRead]
    | output b =>
      cases b <;> simp [Script.evaluate,NativeReceiverSegments.decision,Result.restore,firstRead,
        environmentMemory_norm fits Z A room]
    | pending s q =>
      obtain ⟨good,env,side⟩ := NativeReceiverSkip.pending_valid p B D ports i pub fits Z A room j h s q observedAs
      obtain ⟨t,issued⟩ := Option.isSome_iff_exists.mp good
      have hit : flight h = some t := by unfold NativeReceiverHybrid.first; erw [observedAs]; exact issued
      have tie := reason t hit
      have enough : (NativeReceiverStart.aborted I i pub s t).rank < fuel := by
        change 2*s.envLeft+(s.sideLeft-1)+(if s.next = .side then 1 else 0) < fuel
        split <;> omega
      simp only [hit,Result.restore,firstRead,Snapshot.restore,Snapshot.capture,issued,tie,ite_true]
      exact closed_physical_score I i pub H fits Z A room fuel (NativeReceiverStart.aborted I i pub s t) rfl enough _
  unfold ReceiverSwitch.historyScore
  cases hit : flight h with
  | none =>
    change decline = _
    rw [← ProofInterface.average_const TapeLaw decline]
    apply congrArg (average TapeLaw)
    funext ρ
    exact reject ρ (by intro t eq; rw [hit] at eq; contradiction)
  | some t =>
    dsimp only
    by_cases tie : t false = t true
    · erw [ite_eq_left tie]
      change decline = _
      rw [← ProofInterface.average_const TapeLaw decline]
      apply congrArg (average TapeLaw)
      funext ρ
      exact reject ρ (by intro z eq; rw [hit] at eq; obtain rfl := Option.some.inj eq; exact tie)
    · have delivered : ∃ s q, seen h = .pending s q := by
        unfold NativeReceiverHybrid.first at hit
        cases found : seen h with
        | output | exhausted => erw [found] at hit; contradiction
        | pending s q => exact ⟨s,q,rfl⟩
      obtain ⟨s,q,sel⟩ := delivered
      erw [ite_eq_right tie,split_run_average]
      unfold tapeLaw
      simp only [AdaptiveProof.average_bind,AdaptiveProof.average_map]
      apply congrArg (average (draw (Real.Branches (Prim).Challenge)))
      funext echoes
      apply congrArg (average (draw (Real.Branches (Prim).ChallengeCoins)))
      funext challenge
      apply congrArg (average (Psys).simTape)
      funext proof
      apply congrArg (average (draw (Real.Branches (Prim).MessageCoins)))
      funext payload
      conv_lhs => rw [← memory]
      rw [sel]
      exact packed_fixed_packet p B D ports i pub H fits Z A room j zc ac h s q sel t hit tie
        ⟨echoes,challenge,proof,payload⟩ (incoming h)

include zc ac in
theorem split_table_virtual (δ : ℚ) :
    ReceiverSwitch.firstScore Psys preNow flight view noSecond pub d (D.tables i H) δ .split =
      average TapeLaw (fun ρ => virtualAccept Z A (macroEndpoint p B D ports i pub)
        (virtualStepper p B D ports i pub ρ) word (initialVirtual p B D i pub H Z A) v) := by
  unfold ReceiverSwitch.firstScore
  simp_rw [split_history_average p B D ports i pub H fits Z A room j zc ac v unit δ]
  rw [← AdaptiveProof.average_sum]
  apply congrArg (average TapeLaw)
  funext ρ
  exact (virtual_history_score p B D ports i pub H ρ fits Z A room j v unit zc ac).symm

include zc ac in
theorem split_score_virtual (δ : ℚ) :
    ReceiverSwitch.acceptScore (B.proofSystem i) (pre p B D ports i fits Z A room j v unit)
      (first (R := R) p B D ports i fits Z A room j) (replayAt (R := R) p B D ports i fits Z A room j)
      (noProof (R := R) p B D ports i fits Z A room j) d δ .split =
    average (draw (p.Matrix i)) fun setup => average (D.oracle.sample i) fun table =>
      average (tapeLaw p B i setup) fun ρ =>
        virtualAccept Z A (macroEndpoint p B D ports i setup) (virtualStepper p B D ports i setup ρ)
          (Instance.publicWord I i {1} setup) (initialVirtual p B D i setup table Z A) v := by
  unfold ReceiverSwitch.acceptScore
  rw [← AdaptiveProof.average_uniform]
  apply congrArg (average (draw (p.Matrix i)))
  funext setup
  rw [← HonestSimulation.Packed.average_tables p D i]
  apply congrArg (average (D.oracle.sample i))
  funext table
  exact split_table_virtual p B D ports i setup table fits Z A room j zc ac v unit δ

end EchoOT.NativeImplementation.Receiver
