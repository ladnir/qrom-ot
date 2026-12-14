module

public import EchoOT.NativeSenderReceiptNative
public import EchoOT.SenderSparseBound
import all EchoOT.NativeSenderReceipt
import all EchoOT.NativeSenderReceiptNative
import all EchoOT.Network
import all EchoOT.LocalUC
import all EchoOT.Real
import all EchoOT.Execution
import all EchoOT.SenderSoundness
import all EchoOT.SenderBeforeChoice
import all EchoOT.ReceiverBeforeFlight

/-! Consume exactly one sender packet and return the normal native acknowledgement. -/

public section

namespace EchoOT.NativeSenderReceipt

open LocalUC NativeReplay NativeReplayScheduler NativeCutMap HonestSimulation
open SenderSoundness

variable {K : Type} {P : Real.Primitives K}

def classifyConfirmation : Item P → Receipt P
  | some (.inl (c,π)) => .delivered c π
  | none | some (.inr _) => .abort

def classifyPayload : Item P → PayloadFrame P
  | some (.inr c) => .payload c
  | none | some (.inl _) => .abort

def echoStep (s : St P) (x : P.Challenge) : St P :=
  { s with phase := .payload
           fromReceiver := s.fromReceiver.push (.inr x)
           nextToReceiver := s.nextToReceiver + 1 }

def closeStep (s : St P) (r : Option (Ideal.Output P.Message)) : St P :=
  {s with phase := .closed, nextToReceiver := s.nextToReceiver + 1, output := r}

abbrev abortStep (s : St P) : St P := closeStep s (some .aborted)

section Typed

variable [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge]
variable (ρ : Real.ReceiverTape P) (σ : Real.SenderTape P) (b : Bool)

def confirmStep (s : St P) (t : Real.Branches K) (entry : Item P) : St P :=
  match classifyConfirmation entry with
  | .withheld => s
  | .abort => abortStep s
  | .delivered c π =>
    if P.verify t (Real.keys P t) c π then echoStep s (P.decC ρ.secret (c b))
    else abortStep s

def lastStep (s : St P) (entry : Item P) : St P :=
  match classifyPayload entry with
  | .withheld => s
  | .abort => abortStep s
  | .payload c => closeStep s (some (.received (P.decM ρ.secret (c b))))

omit [AddCommGroup K] [DecidableEq K] [DecidableEq P.Challenge] in
/-- The final selected native decryption has the same receiver output as
supplying both extracted messages to the ideal input and releasing it. -/
theorem lastStep_from_ideal (s : St P) (entry : Item P) (secrets : Real.Branches P.Secret)
    (selected : secrets b = ρ.secret) :
    lastStep ρ b s entry = closeStep s (lastOutput P secrets b .extracted (classifyPayload entry)) := by
  rw [← lastOutput_eq]
  rcases entry with _ | (_ | _) <;> simp [lastStep,classifyPayload,lastOutput,selected]

theorem confirm_route (s : St P) (t : Real.Branches K) (item : Item P)
    (phase : s.phase = .confirmation t) (queued : s.fromSender[s.nextToReceiver]? = some item) :
    Network.netStep {0} .deliverToReceiver (native ρ σ b s) =
      (.ok,native ρ σ b (confirmStep ρ b s t item)) := by
  rcases item with _ | (⟨c,π⟩ | _)
  · simp [Network.netStep, Network.deliverToReceiver, Network.receiverActivate, Real.receiverStep,
      native, receiver, phase, queued, confirmStep, classifyConfirmation, closeStep, SenderBeforeChoice.unpack]
  · by_cases checked : P.verify t (Real.keys P t) c π = true <;>
      simp [Network.netStep, Network.deliverToReceiver, Network.receiverActivate, Real.receiverStep,
        native, receiver, phase, queued, confirmStep, classifyConfirmation, closeStep, echoStep,
        SenderBeforeChoice.unpack, ReceiverBeforeFlight.unpack, checked]
  · simp [Network.netStep, Network.deliverToReceiver, Network.receiverActivate, Real.receiverStep,
      native, receiver, phase, queued, confirmStep, classifyConfirmation, closeStep, SenderBeforeChoice.unpack]

theorem last_route (s : St P) (item : Item P)
    (phase : s.phase = .payload) (queued : s.fromSender[s.nextToReceiver]? = some item) :
    Network.netStep {0} .deliverToReceiver (native ρ σ b s) =
      (.ok,native ρ σ b (lastStep ρ b s item)) := by
  rcases item with _ | (⟨_,_⟩ | _) <;>
    simp [Network.netStep, Network.deliverToReceiver, Network.receiverActivate, Real.receiverStep,
      native, receiver, phase, queued, lastStep, classifyPayload, closeStep, SenderBeforeChoice.unpack]

end Typed

section Native

variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i) (G : O.Table i)
variable (ρ : Real.ReceiverTape ((I.routines i pub).bind G))
variable (σ : Real.SenderTape ((I.routines i pub).bind G)) (b : Bool)

theorem pending_delivery (s : Snapshot (Short I i pub)) (q : Request)
    (item : Item (Base I i pub)) (h : pending I i pub s q = some item) :
    ∃ w, q = .side (.schedule w) ∧ (I.realQuery i pub).decode w = some .deliverToReceiver ∧
      due s.endpoint = some item := by
  cases q with
  | environment a =>
    cases a with
    | party j w => cases hd : (I.partyInput i pub).decode w <;> simp [pending,decoded,endpoint,cut,hd] at h
    | _ => simp [pending,decoded,endpoint] at h
  | side a =>
    cases a with
    | party j w => cases hd : (I.partyInput i pub).decode w <;> simp [pending,decoded,endpoint,cut,hd] at h
    | schedule w =>
      cases hd : (I.realQuery i pub).decode w with
      | none => simp [pending,decoded,endpoint,hd] at h
      | some command =>
        cases command <;> simp [pending,decoded,endpoint,cut,hd] at h
        exact ⟨w,rfl,hd,h⟩
    | _ => simp [pending,decoded,endpoint] at h

def delivered (s : Snapshot (Short I i pub)) (next : Short I i pub) : Snapshot (Short I i pub) :=
  { s with endpoint := next
           mail := .reply (true :: (I.realReply i pub).encode .ok)
           sideLeft := s.sideLeft - 1 }

theorem route_delivery (s : Snapshot (Short I i pub)) (q : Request) (t : Short I i pub)
    (item : Item (Base I i pub)) (h : pending I i pub s q = some item)
    (nativeStep :
      (I.real i {0} pub G).route (native ρ σ b s.endpoint) (.network .deliverToReceiver) =
        (.network .ok, native ρ σ b t)) :
    q.route (I.real i {0} pub G) (cursorMap (native ρ σ b) (s.restore G)) =
      .resume (cursorMap (native ρ σ b) ((delivered I i pub s t).restore G)) := by
  obtain ⟨w,rfl,hd,_⟩ := pending_delivery I i pub s q item h
  have decoded : (I.real i {0} pub G).networkQuery.decode w = some .deliverToReceiver := hd
  simp only [Request.route,sideStep,cursorMap,Snapshot.restore,delivered,decoded,call,
    nativeStep, acknowledge]
  rfl

theorem route_confirmation (s : Snapshot (Short I i pub)) (q : Request)
    (t : Real.Branches (I.K i)) (item : Item (Base I i pub))
    (phase : s.endpoint.phase = .confirmation t) (h : pending I i pub s q = some item) :
    letI := I.group i
    q.route (I.real i {0} pub G) (cursorMap (native ρ σ b) (s.restore G)) =
      .resume (cursorMap (native ρ σ b)
        ((delivered I i pub s (confirmStep (P := (I.routines i pub).bind G) ρ b s.endpoint t item)).restore G)) := by
  let := I.group i
  let := I.eqKey i
  let : DecidableEq ((I.routines i pub).bind G).Challenge := I.eqChallenge i pub
  obtain ⟨_,_,_,dueNow⟩ := pending_delivery I i pub s q item h
  have queued : s.endpoint.fromSender[s.endpoint.nextToReceiver]? = some item := by
    simpa only [due,phase] using dueNow
  apply route_delivery I i pub G ρ σ b s q _ item h
  let Q := I.routines i pub
  change Prod.map (Q.reply G) id
    (Prod.map Execution.Reply.network id (Network.netStep {0} .deliverToReceiver (native ρ σ b s.endpoint))) = _
  rw [confirm_route ρ σ b s.endpoint t item phase queued]
  rfl

theorem route_payload (s : Snapshot (Short I i pub)) (q : Request)
    (item : Item (Base I i pub)) (phase : s.endpoint.phase = .payload)
    (h : pending I i pub s q = some item) :
    q.route (I.real i {0} pub G) (cursorMap (native ρ σ b) (s.restore G)) =
      .resume (cursorMap (native ρ σ b)
        ((delivered I i pub s (lastStep (P := (I.routines i pub).bind G) ρ b s.endpoint item)).restore G)) := by
  let := I.group i
  let := I.eqKey i
  let : DecidableEq ((I.routines i pub).bind G).Challenge := I.eqChallenge i pub
  obtain ⟨_,_,_,dueNow⟩ := pending_delivery I i pub s q item h
  have queued : s.endpoint.fromSender[s.endpoint.nextToReceiver]? = some item := by
    simpa only [due,phase] using dueNow
  apply route_delivery I i pub G ρ σ b s q _ item h
  let Q := I.routines i pub
  change Prod.map (Q.reply G) id
    (Prod.map Execution.Reply.network id (Network.netStep {0} .deliverToReceiver (native ρ σ b s.endpoint))) = _
  rw [last_route ρ σ b s.endpoint item phase queued]
  rfl

/-- The same acknowledgement and FIFO consumption occur when the receiver's
result is obtained from the ideal offer and release computation. -/
theorem route_payload_extracted (s : Snapshot (Short I i pub)) (q : Request)
    (item : Item (Base I i pub)) (phase : s.endpoint.phase = .payload)
    (h : pending I i pub s q = some item)
    (secrets : Real.Branches ((I.routines i pub).bind G).Secret)
    (selected : secrets b = ρ.secret) :
    q.route (I.real i {0} pub G) (cursorMap (native ρ σ b) (s.restore G)) =
      .resume (cursorMap (native ρ σ b)
        ((delivered I i pub s (closeStep s.endpoint
          (lastOutput ((I.routines i pub).bind G) secrets b .extracted
            (classifyPayload (P := (I.routines i pub).bind G) item)))).restore G)) :=
  (route_payload I i pub G ρ σ b s q item phase h).trans
    (congrArg (fun update => LocalUC.Progress.resume
      (cursorMap (native ρ σ b) ((delivered I i pub s update).restore G)))
      (lastStep_from_ideal ρ b s.endpoint item secrets selected))

end Native

section FirstFlight

variable {Keys Qry Val Pad : ℕ → Type}
  [∀ j, Fintype (Keys j)] [∀ j, Nonempty (Keys j)] [∀ j, Fintype (Val j)] [∀ j, Nonempty (Val j)]
variable (D : ProofDomains.Family Keys Qry Val Pad) (i : ℕ) (I : Instance D.oracle) (pub : I.Public i)
variable (G : D.oracle.Table i)
variable (ρ : Real.ReceiverTape ((I.routines i pub).bind G))
variable (σ : Real.SenderTape ((I.routines i pub).bind G)) (b : Bool)
variable (Z A : Controller D.oracle) {R : Type} [Fintype R]

set_option backward.isDefEq.respectTransparency false in
/-- A sent first flight enters the stopped confirmation execution at the
same cursor that the LWE continuation uses. The leaf still holds the live workspace. -/
theorem installed_receipt_eq (s : Snapshot (SenderBeforeChoice.Short I i pub))
    (t : Real.Branches (I.K i)) (v : World Z A (R := R) i) :
    let r := firstSnapshot I i pub s t
    (NativeReplay.run Z A (endpoint I i pub) (I.publicWord i {0} pub)
      (fun u q => stopped I i pub (Snapshot.capture u) q) (r.rank+1) (r.restore G)).score
        (fun leaf ψ => NativeReplay.native Z A (I.real i {0} pub G) (I.publicWord i {0} pub)
          (leafMap (native ρ σ b) leaf) ψ) v =
      NativeSenderChoiceFlight.resumeScore D i I pub G ρ σ Z A G s (.sent b t) v := by
  let r := firstSnapshot I i pub s t
  let selected := NativeReplay.native (R := R) Z A (I.real i {0} pub G) (I.publicWord i {0} pub)
  let short := NativeReplay.run (R := R) Z A (endpoint I i pub) (I.publicWord i {0} pub)
    (fun u q => stopped I i pub (Snapshot.capture u) q) (r.rank+1) (r.restore G)
  let f : Short I i pub → Network.State ((I.routines i pub).bind G) := native ρ σ b
  let c := cursorMap f (r.restore G)
  change short.score (fun l => selected (leafMap f l)) v = _
  calc
    _ = (map (leafMap f) short).score selected v := (score_map _ _ _ _).symm
    _ = (NativeReplay.run Z A (I.real i {0} pub G) (I.publicWord i {0} pub)
        (nativeStop I i pub G) (r.rank+1) c).score selected v :=
      congrArg (fun tree => tree.score selected v) (replay_at I i pub G ρ σ b Z A (r.rank+1) r).symm
    _ = LocalUC.accept Z A (I.real i {0} pub G) (I.publicWord i {0} pub) c v :=
      NativeReplay.run_native Z A (I.real i {0} pub G) _ _ _ _ v (Nat.lt_succ_self r.rank)
    _ = _ := congrArg (fun q => LocalUC.accept Z A (I.real i {0} pub G) (I.publicWord i {0} pub) q v)
      (install_sent D i I pub G ρ σ b s t).symm

end FirstFlight

end EchoOT.NativeSenderReceipt
