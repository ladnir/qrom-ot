module

public import EchoOT.NativeImplementationReceiverPhysical
import all EchoOT.NativeReceiverFixed
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeImplementationReceiverOffer
import all EchoOT.NativeImplementationReceiverEcho
import all EchoOT.NativeImplementationReceiverReplay
import all EchoOT.NativeReplay

/-! Exact fixed-tape readouts for the replay's measured echo and offer stages. -/

public section
namespace EchoOT.NativeImplementation.Receiver

open LocalUC NativeReplay NativeReplayScheduler NativeReplayActors NativeReplayTimeline
open ReceiverMachine ReceiverAfterChallenge NativeReceiverSegments NativeReceiverFixed
open scoped Classical

variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i) (H : O.Table i)
  {SC : Type} (ρ : ReceiverMachine.Tape (I.primitives i pub) SC) (z : (I.primitives i pub).Message)
  (keys : Real.Branches (I.K i))
variable {W : ℕ} {R : Type} [Fintype R] (fits : O.addressWidth i + O.answerWidth i ≤ W)
  (Z A : Controller O) (room : Room Z A i W) (ec sc : ℕ)

local notation "P" => I.primitives i pub
local notation "M" => endpoint I i pub
local notation "word" => I.publicWord i {1} pub
local notation "Shadow" => Short I i pub
local notation "mem" => environmentMemory fits Z A room.zMemory room.aMemory
local notation "Phys" => NativeReplaySharedActivation.Space fits (Ref W R)
local notation "Table" => NativeReplaySignature.sessionTable O i H
local notation "fuel" => 2*ec+sc+2
local notation "finish" => finishAt (R := R) I i pub H fits Z A room ec sc

noncomputable def fixedOffer (b : Bool) (result : Result Shadow) (v : Phys) : ℝ :=
  match offer I i pub (some result) with
  | none => finish result .wait v
  | some m => finish result (.send (splitCipher P ρ z keys b m)) v

theorem fixedOffer_zero (b : Bool) (result : Result Shadow) :
    fixedOffer (R := R) I i pub H ρ z keys fits Z A room ec sc b result 0 = 0 := by
  unfold fixedOffer
  split <;> apply finish_zero

private theorem accept_zero (s : Cursor O i Shadow) :
    accept Z A M word s (0 : World Z A (R := R) i) = 0 := by
  have live := accept_bounds Z A M word s (0 : World Z A (R := R) i)
  exact le_antisymm (live.2.trans (by simp)) live.1

theorem lateRead_zero (b : Bool) (result : Leaf O i Shadow) : lateRead I i pub ρ z keys b Z A result
    (0 : World Z A (R := R) i) = 0 := by
  cases result with
  | output bit => cases bit <;> simp [lateRead]
  | exhausted => rfl
  | pending s q =>
    simp only [lateRead]
    split
    · apply accept_zero
    · rfl

theorem fixed_offer_score (b : Bool) (s : Snapshot Shadow) (ready : allowed .offer s.endpoint.phase)
    (env : s.envLeft ≤ ec) (side : s.sideLeft ≤ sc) (v : World Z A (R := R) i) :
    (runFrom (R := R) I i pub fits Z A room fuel true s).evaluate Table
        (fixedOffer (R := R) I i pub H ρ z keys fits Z A room ec sc b) (mem v) =
      (NativeReplay.run Z A M word (shadowStop I i pub) fuel (s.restore H)).score
        (lateRead I i pub ρ z keys b Z A) v := by
  apply run_physical_read I i pub H fits Z A room fuel s (context I i pub .offer s.endpoint.addresses ec sc)
    (run_context (R := R) I i pub fits Z A room fuel .offer s ready ec sc env side)
    _ (fixedOffer_zero I i pub H ρ z keys fits Z A room ec sc b) _ (lateRead_zero I i pub ρ z keys Z A b) _ v
  intro result valid ψ
  cases result with
  | output bit => cases bit <;> simp [fixedOffer,offer,event,finishAt,NativeReceiverSegments.finish,
      Script.evaluate,decision,Result.restore,lateRead,environmentMemory_norm fits Z A room]
  | exhausted => rfl
  | pending u q =>
    obtain ⟨e,issued,kind,receipt,_,eclock,sclock⟩ := at_boundary I i pub u q .offer s.endpoint.addresses ec sc valid
    cases e with
    | echo => contradiction
    | late m =>
      simp only [fixedOffer,offer,Option.bind_some,issued,Result.restore,lateRead,Snapshot.capture,Snapshot.restore]
      change finish (.pending u q) (.send (splitCipher P ρ z keys b m)) (mem ψ) =
        accept Z A M word ((applyNotice I i pub u q (.send (splitCipher P ρ z keys b m))).restore H) ψ
      exact finish_physical_closed I i pub H fits Z A room ec sc u q receipt eclock sclock _ (by simp) ψ

local instance : DecidableEq (P).Challenge := I.eqChallenge i pub

noncomputable def fixedEcho (result : Result Shadow) (v : Phys) : ℝ :=
  match echo I i pub (some result) with
  | none => finish result .wait v
  | some x =>
    match SplitEcho.extract (ρ.echoes false) (ρ.echoes true) x with
    | none => finish result .abort v
    | some b => (untilOffer (R := R) I i pub fits Z A room fuel result).evaluate Table
        (fixedOffer (R := R) I i pub H ρ z keys fits Z A room ec sc b) v

private theorem eval_zero {U V X B : Type} [Fintype U] [Fintype V] [Fintype X] {w : ℕ}
    (s : Script U V X w B) (g : U → BitVec w)
    (read : B → Hybrid.Registers U w V → ℝ) (zero : ∀ b, read b 0 = 0) : s.evaluate g read 0 = 0 := by
  induction s with
  | terminal b => exact zero b
  | localStep _ _ ih | oracle _ _ _ ih => simpa only [Script.evaluate,map_zero] using ih
  | observe _ _ ih => simp [Script.evaluate,ih]

theorem fixedEcho_zero (result : Result Shadow) :
    fixedEcho (R := R) I i pub H ρ z keys fits Z A room ec sc result 0 = 0 := by
  unfold fixedEcho
  split
  · apply finish_zero
  · split
    · apply finish_zero
    · exact eval_zero _ _ _ (fixedOffer_zero I i pub H ρ z keys fits Z A room ec sc _)

private theorem tree_zero {U B : Type} [Fintype U] (t : Tree U B)
    (r : B → EuclideanSpace ℂ U → ℝ) (zero : ∀ b, r b 0 = 0) : t.score r 0 = 0 := by
  induction t with
  | leaf b => exact zero b
  | observe c e next ih => simp [Tree.score,ih]

theorem echoRead_zero (result : Leaf O i Shadow) : echoRead I i pub ρ z keys Z A result
    (0 : World Z A (R := R) i) = 0 := by
  cases result with
  | output b => cases b <;> simp [echoRead]
  | exhausted => rfl
  | pending s q =>
    simp only [echoRead]
    split
    · split
      · apply tree_zero
        exact lateRead_zero I i pub ρ z keys Z A _
      · apply accept_zero
    · rfl

theorem fixed_echo_score (s : Snapshot Shadow) (ready : allowed .echo s.endpoint.phase)
    (env : s.envLeft ≤ ec) (side : s.sideLeft ≤ sc) (v : World Z A (R := R) i) :
    (runFrom (R := R) I i pub fits Z A room fuel true s).evaluate Table
        (fixedEcho (R := R) I i pub H ρ z keys fits Z A room ec sc) (mem v) =
      (NativeReplay.run Z A M word (shadowStop I i pub) fuel (s.restore H)).score (echoRead I i pub ρ z keys Z A) v := by
  apply run_physical_read I i pub H fits Z A room fuel s (context I i pub .echo s.endpoint.addresses ec sc)
    (run_context (R := R) I i pub fits Z A room fuel .echo s ready ec sc env side)
    _ (fixedEcho_zero I i pub H ρ z keys fits Z A room ec sc) _ (echoRead_zero I i pub ρ z keys Z A) _ v
  intro result valid ψ
  cases result with
  | output bit => cases bit <;> simp [fixedEcho,echo,event,finishAt,NativeReceiverSegments.finish,Script.evaluate,
      decision,Result.restore,echoRead,environmentMemory_norm fits Z A room]
  | exhausted => rfl
  | pending u q =>
    obtain ⟨e,issued,kind,receipt,_,eclock,sclock⟩ := at_boundary I i pub u q .echo s.endpoint.addresses ec sc valid
    cases e with
    | late => contradiction
    | echo x earlier =>
      cases picked : SplitEcho.extract (ρ.echoes false) (ρ.echoes true) x with
      | none =>
        simp only [fixedEcho,echo,Option.bind_some,issued,picked,Result.restore,echoRead,Snapshot.capture,
          Snapshot.restore,cursorNotice,splitNotice]
        exact finish_physical_closed I i pub H fits Z A room ec sc u q receipt eclock sclock _ (by simp) ψ
      | some b =>
        cases earlier with
        | some m =>
          simp only [fixedEcho,echo,Option.bind_some,issued,picked,Result.restore,echoRead,Snapshot.capture,
            Snapshot.restore,cursorNotice,splitNotice,untilOffer,Script.evaluate,fixedOffer,offer]
          exact finish_physical_closed I i pub H fits Z A room ec sc u q receipt eclock sclock _ (by simp) ψ
        | none =>
          let next := applyNotice I i pub u q .wait
          obtain ⟨phase,_,e',s'⟩ := installed I i pub u q receipt .wait
          have offer : allowed .offer next.endpoint.phase := by
            change allowed .offer (applyNotice I i pub u q .wait).endpoint.phase
            rw [phase]; rfl
          have stage := fixed_offer_score I i pub H ρ z keys fits Z A room ec sc b next offer
            (e'.trans eclock) (s'.trans sclock) ψ
          have left : (next.restore H).rank < fuel := updated_rank I i pub u q .wait ec sc eclock sclock
          rw [replay_fuel_eq (R := R) Z A M word (shadowStop I i pub) fuel ((next.restore H).rank+1)
            (next.restore H) left (Nat.lt_succ_self _)] at stage
          simp only [fixedEcho,echo,Option.bind_some,issued,picked,Result.restore,echoRead,Snapshot.capture,
            Snapshot.restore,cursorNotice,splitNotice,untilOffer]
          exact stage

end EchoOT.NativeImplementation.Receiver
