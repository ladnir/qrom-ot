module

public import EchoOT.NativeReceiverEvent
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeReceiverResume
import all EchoOT.NativeReceiverPhases
import all EchoOT.NativeReceiverPostScore
import all EchoOT.NativeReceiverHistory
import all EchoOT.NativeReceiverEvent
import all EchoOT.ReceiverRoundResume
import all EchoOT.NativeCutMap
import all EchoOT.NativeReplay

/-! The native corrupt-receiver execution with fixed genuine private coins.
The echo and offer are measured at their actual delivery activations. -/
public section
namespace EchoOT.NativeReceiverFixed
open LocalUC NativeReplay NativeReplayActors NativeReplayScheduler NativeReplayTimeline
open ReceiverAfterChallenge NativeReceiverSegments
variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i) (H : O.Table i)
variable (ρ : Real.ReceiverTape ((I.routines i pub).bind H)) (σ : Real.SenderTape ((I.routines i pub).bind H))
local notation "Prim" => I.primitives i pub
local notation "Live" => OracleRoutines.bind (Instance.routines I i pub) H
variable {W : ℕ} {R : Type} [Fintype R] (fits : O.addressWidth i + O.answerWidth i ≤ W)
  (Z A : Controller O) (room : Room Z A i W) (ec sc : ℕ)
local notation "fuel" => (2*ec+sc+2)
local notation "Shadow" => Short I i pub
local notation "Phys" => NativeReplaySharedActivation.Space fits (Ref W R)
local notation "mem" => environmentMemory fits Z A room.zMemory room.aMemory
local notation "G" => NativeReplaySignature.sessionTable O i H
local notation "nativeScore" => accept Z A (Instance.real I i {1} pub H) (Instance.publicWord I i {1} pub)
local notation "readTail" => tail I i pub H ρ σ Z A
local instance : AddCommGroup (I.K i) := I.group i
local instance : DecidableEq (I.K i) := I.eqKey i
local instance : DecidableEq (Live).Challenge := I.eqChallenge i pub
local instance : DecidableEq (I.primitives i pub).Challenge := I.eqChallenge i pub

private theorem evaluate_zero {U V X B : Type} [Fintype U] [Fintype V] [Fintype X] {w : ℕ}
    (s : Script U V X w B) (g : U → BitVec w)
    (read : B → Hybrid.Registers U w V → ℝ) (zero : ∀ b, read b 0 = 0) :
    s.evaluate g read 0 = 0 := by
  induction s with
  | terminal b => exact zero b
  | localStep _ _ ih | oracle _ _ _ ih => simpa only [Script.evaluate,map_zero] using ih
  | observe _ _ ih => simp [Script.evaluate,ih]

noncomputable def finishAt (b : Result Shadow) (out : Notice (Prim).MessageCipher) (u : Phys) : ℝ :=
  (finish I i pub fits Z A room fuel b out).evaluate G (fun r v => if decision I i pub (some r) then ‖v‖^2 else 0) u

local notation "endAt" => finishAt I i pub H fits Z A room ec sc

noncomputable def offerAt (t : Real.Branches (I.K i)) (b : Result Shadow) (u : Phys) : ℝ :=
  match offer I i pub (some b) with
  | none => endAt b .wait u
  | some m => endAt b (.send (Real.messageCiphertexts (Live) t σ m)) u

local notation "payAt" => offerAt I i pub H σ fits Z A room ec sc

open scoped Classical in
noncomputable def echoAt (t : Real.Branches (I.K i)) (b : Result Shadow) (u : Phys) : ℝ :=
  match echo I i pub (some b) with
  | none => endAt b .wait u
  | some x =>
    if x = σ.challenge then (untilOffer I i pub fits Z A room fuel b).evaluate G (payAt t) u
    else endAt b .abort u

theorem finish_zero (b : Result Shadow) (out : Notice (Prim).MessageCipher) :
    endAt b out (0 : Phys) = 0 := evaluate_zero _ _ _ (by simp)

theorem offer_zero (t : Real.Branches (I.K i)) (b : Result Shadow) :
    payAt t b (0 : Phys) = 0 := by unfold offerAt; split <;> apply finish_zero

theorem echo_zero (t : Real.Branches (I.K i)) (b : Result Shadow) :
    echoAt I i pub H σ fits Z A room ec sc t b (0 : Phys) = 0 := by
  unfold echoAt
  split
  · apply finish_zero
  · split
    · exact evaluate_zero _ _ _ (offer_zero I i pub H σ fits Z A room ec sc t)
    · apply finish_zero

theorem finish_pending (s : Snapshot Shadow) (q : Request) (rec : Receipt q) (env : s.envLeft ≤ ec) (side : s.sideLeft ≤ sc)
    (out : Notice (Prim).MessageCipher) (closed : out ≠ .wait) (v : World Z A (R := R) i) :
    endAt (.pending s q) out (mem v) =
      nativeScore (cursor I i pub H ρ σ (applyNotice I i pub s q out)) v := by
  apply terminal_score I i pub H ρ σ fits Z A room fuel _ _ (updated_rank I i pub s q out ec sc env side) v
  have st := (installed I i pub s q rec out).1
  cases out <;> first | exact st | contradiction

theorem offer_correct (t : Real.Branches (I.K i)) (b : Result Shadow) (ok : context I i pub .offer t ec sc b)
    (v : World Z A (R := R) i) : payAt t b (mem v) = readTail b v := by
  cases b with
  | output bit => cases bit <;> simp [offerAt,offer,event,finishAt,finish,Script.evaluate,decision,tail,
      Result.restore,NativeCutMap.leafMap,NativeReplay.native,environmentMemory_norm fits Z A room]
  | exhausted => rfl
  | pending s q =>
    obtain ⟨e,issued,st,rec,addr,env,side⟩ := at_boundary I i pub s q .offer t ec sc ok
    cases e with
    | echo => contradiction
    | late m =>
      rw [tail_at I i pub H ρ σ Z A s q (.late m) issued]
      simp only [offerAt,offer,Option.bind_some,issued,actualNotice,addr]
      exact finish_pending I i pub H ρ σ fits Z A room ec sc s q rec env side _ (by simp) v

theorem echo_correct (t : Real.Branches (I.K i)) (b : Result Shadow) (ok : context I i pub .echo t ec sc b)
    (v : World Z A (R := R) i) :
    echoAt I i pub H σ fits Z A room ec sc t b (mem v) = readTail b v := by
  classical
  cases b with
  | output bit => cases bit <;> simp [echoAt,echo,event,finishAt,finish,Script.evaluate,decision,tail,
      Result.restore,NativeCutMap.leafMap,NativeReplay.native,environmentMemory_norm fits Z A room]
  | exhausted => rfl
  | pending s q =>
    obtain ⟨e,issued,st,rec,addr,env,side⟩ := at_boundary I i pub s q .echo t ec sc ok
    cases e with
    | late => contradiction
    | echo x m =>
      rw [tail_at I i pub H ρ σ Z A s q (.echo x m) issued]
      by_cases matchEcho : x = σ.challenge
      · cases m with
        | some msgs =>
          simp only [echoAt,echo,Option.bind_some,issued,matchEcho,untilOffer,
            Script.evaluate,offerAt,offer,actualNotice,afterEcho,addr]
          split_ifs <;> try contradiction
          exact finish_pending I i pub H ρ σ fits Z A room ec sc s q rec env side (.send (Real.messageCiphertexts (Live) t σ msgs)) (by simp) v
        | none =>
          let next := applyNotice I i pub s q .wait
          obtain ⟨ph,keys,ec',sc'⟩ := installed I i pub s q rec .wait
          have start : allowed .offer next.endpoint.phase := by
            change allowed .offer (applyNotice I i pub s q .wait).endpoint.phase
            rw [ph]; rfl
          have after := run_context (R := R) I i pub fits Z A room fuel .offer next start ec sc
            (ec'.trans env) (sc'.trans side)
          have sameKeys : next.endpoint.addresses = t := keys.trans addr
          rw [sameKeys] at after
          have correct := run_score_with I i pub H ρ σ fits Z A room fuel next
            (context I i pub .offer t ec sc) after (updated_rank I i pub s q .wait ec sc env side)
            (payAt t) (offer_zero I i pub H σ fits Z A room ec sc t)
            (offer_correct I i pub H ρ σ fits Z A room ec sc t) v
          simp only [echoAt,echo,Option.bind_some,issued,matchEcho,untilOffer,actualNotice,afterEcho]
          split_ifs <;> first | contradiction | exact correct
      · simp only [echoAt,echo,Option.bind_some,issued,matchEcho,↓reduceIte,actualNotice,afterEcho]
        split_ifs <;> try contradiction
        exact finish_pending I i pub H ρ σ fits Z A room ec sc s q rec env side .abort (by simp) v

theorem honest_post (s : Snapshot Shadow) (wait : allowed .echo s.endpoint.phase)
    (env : s.envLeft ≤ ec) (side : s.sideLeft ≤ sc) (v : World Z A (R := R) i) :
    (runFrom I i pub fits Z A room fuel true s).evaluate G
        (echoAt I i pub H σ fits Z A room ec sc s.endpoint.addresses) (mem v) =
      nativeScore (cursor I i pub H ρ σ s) v := by
  have enough : s.rank < fuel := by unfold Snapshot.rank; split <;> omega
  exact run_score_with I i pub H ρ σ fits Z A room fuel s
    (context I i pub .echo s.endpoint.addresses ec sc)
    (run_context I i pub fits Z A room fuel .echo s wait ec sc env side) enough _
    (echo_zero I i pub H σ fits Z A room ec sc s.endpoint.addresses)
    (echo_correct I i pub H ρ σ fits Z A room ec sc s.endpoint.addresses) v

end EchoOT.NativeReceiverFixed
