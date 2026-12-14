module

public import EchoOT.NativeImplementationReceiverWhole
public import EchoOT.NativeReceiverFixed
public import EchoOT.NativeSenderReceiptMeasured
import all EchoOT.NativeReceiverSegments
import all EchoOT.NativeReceiverFixed
import all EchoOT.NativeReceiverPhases
import all EchoOT.NativeReceiverHistory
import all EchoOT.NativeReceiverEvent
import all EchoOT.NativeReplay
import all EchoOT.NativeImplementationReceiverSchedule

/-! Evaluate a retained native receiver continuation in its physical replay
workspace. Padding and the stored history preserve the decision weight. -/

public section
namespace EchoOT.NativeImplementation.Receiver

open LocalUC NativeReplay NativeReplayScheduler NativeReplayActors NativeReplayTimeline
open ReceiverAfterChallenge NativeReceiverSegments NativeReceiverFixed
open scoped Classical

variable {O : Oracle} (I : Instance O) (i : ℕ) (pub : I.Public i) (H : O.Table i)
variable {W : ℕ} {R : Type} [Fintype R] (fits : O.addressWidth i + O.answerWidth i ≤ W)
  (Z A : Controller O) (room : Room Z A i W) (fuel : ℕ)

local notation "M" => endpoint I i pub
local notation "word" => I.publicWord i {1} pub
local notation "Shadow" => Short I i pub
local notation "mem" => environmentMemory fits Z A room.zMemory room.aMemory
local notation "recover" => NativeSenderChoiceState.recover fits Z A room.zMemory room.aMemory
local notation "Phys" => NativeReplaySharedActivation.Space fits (Ref W R)
local notation "Table" => NativeReplaySignature.sessionTable O i H

theorem run_physical_read (s : Snapshot Shadow) (good : Result Shadow → Prop)
    (holds : (runFrom (R := R) I i pub fits Z A room fuel true s).every good)
    (f : Result Shadow → Phys → ℝ) (fzero : ∀ b, f b 0 = 0)
    (r : Leaf O i Shadow → World Z A (R := R) i → ℝ) (rzero : ∀ b, r b 0 = 0)
    (same : ∀ b, good b → ∀ v : World Z A (R := R) i, f b (mem v) = r (b.restore H) v)
    (v : World Z A (R := R) i) :
    (runFrom (R := R) I i pub fits Z A room fuel true s).evaluate Table f (mem v) =
      (NativeReplay.run Z A M word (shadowStop I i pub) fuel (s.restore H)).score r v := by
  let safe := fun b (u : Phys) => if good b then f b u else r (b.restore H) (recover u)
  have zero (b) : safe b 0 = 0 := by
    by_cases h : good b <;> simp [safe,h,fzero,rzero]
  have agree (b) (ψ : World Z A (R := R) i) : safe b (mem ψ) = r (b.restore H) ψ := by
    by_cases ok : good b
    · exact (ite_eq_left ok).trans (same b ok ψ)
    · simp [safe,ok,NativeSenderChoiceState.recover_environmentMemory]
  calc
    _ = _ := NativeSenderReceipt.evaluate_congr_on _ _ good holds f safe
      (fun b ok => funext (fun ψ => (ite_eq_left ok).symm)) _
    _ = _ := by
      have eq := run_evaluate M fits Z A word room H rfl
        (fun t q => true && ((NativeCutMap.decoded M q).bind (cut t.endpoint)).isSome)
        fuel s safe zero r agree v
      have stops : (fun (t : Cursor O i Shadow) q =>
          true && ((NativeCutMap.decoded M q).bind (cut (Snapshot.capture t).endpoint)).isSome) =
          shadowStop I i pub := rfl
      rw [stops] at eq
      exact eq

theorem native_score_zero {O : Oracle} {i : ℕ} {T R : Type} [Fintype R]
    (Z A : Controller O) (N : Endpoint O i T) (pub : Word) (b : Leaf O i T) :
    NativeReplay.native Z A (R := R) N pub b 0 = 0 := by
  cases b with
  | output b => cases b <;> simp [NativeReplay.native]
  | exhausted => rfl
  | pending s q =>
    simp only [NativeReplay.native]
    cases q.route N s with
    | done b => cases b <;> simp
    | resume t =>
      have bound := LocalUC.accept_bounds Z A N pub t (0 : World Z A (R := R) i)
      exact le_antisymm (bound.2.trans (by simp)) bound.1

theorem replay_fuel_eq {O : Oracle} {i : ℕ} {T R : Type} [Fintype R]
    (Z A : Controller O) (N : Endpoint O i T) (pub : Word)
    (stop : Cursor O i T → NativeReplay.Request → Bool) (f g : ℕ) (s : Cursor O i T)
    (hf : s.rank < f) (hg : s.rank < g) :
    NativeReplay.run (R := R) Z A N pub stop f s = NativeReplay.run Z A N pub stop g s := by
  induction f generalizing g s with
  | zero => omega
  | succ f ih =>
    cases g with
    | zero => omega
    | succ g =>
      cases owner : s.next with
      | environment =>
        by_cases spent : s.envLeft = 0
        · simp [runWith,owner,spent]
        · simp only [runWith,owner,spent,↓reduceIte]
          congr 1; funext o
          let a := EnvAction.decode (List.ofFn o)
          change routeNode N stop s (.environment a) (NativeReplay.run Z A N pub stop f) =
            routeNode N stop s (.environment a) (NativeReplay.run Z A N pub stop g)
          simp only [routeNode]
          split
          · rfl
          · simp only [NativeReplay.Request.route]
            cases h : envStep N s a with
            | done b => rfl
            | resume u =>
              have lt := envStep_rank N s a owner spent h
              exact ih g u (by omega) (by omega)
      | side =>
        by_cases spent : s.sideLeft = 0
        · simp only [runWith,owner,spent,↓reduceIte]
          apply ih g _ <;> simp [Cursor.rank,owner] at hf hg ⊢ <;> omega
        · simp only [runWith,owner,spent,↓reduceIte]
          congr 1; funext o
          let a := SideAction.decode (List.ofFn o)
          change routeNode N stop s (.side a) (NativeReplay.run Z A N pub stop f) =
            routeNode N stop s (.side a) (NativeReplay.run Z A N pub stop g)
          simp only [routeNode]
          split
          · rfl
          · have lt := sideStep_rank N s a owner spent
            exact ih g (sideStep N s a) (by omega) (by omega)

theorem closed_physical_score (s : Snapshot Shadow) (closed : s.endpoint.phase = .closed)
    (enough : s.rank < fuel) (v : World Z A (R := R) i) :
    (runFrom (R := R) I i pub fits Z A room fuel true s).evaluate Table
      (fun b u => if decision I i pub (some b) then ‖u‖^2 else 0) (mem v) =
      accept Z A M word (s.restore H) v := by
  have stages : allowed .done s.endpoint.phase := by rw [closed]; trivial
  have same := run_physical_read I i pub H fits Z A room fuel s (valid I i pub .done)
    (run_phase (R := R) I i pub fits Z A room fuel .done s stages)
    (fun b (u : Phys) => if decision I i pub (some b) then ‖u‖^2 else 0) (by simp)
    (NativeReplay.native Z A M word) (native_score_zero Z A M word) (by
      intro b ok ψ
      have term := done_terminal I i pub b ok
      cases b with
      | output b => cases b <;> simp [decision,Result.restore,NativeReplay.native,
          environmentMemory_norm fits Z A room]
      | exhausted => rfl
      | pending => contradiction) v
  have qty : (s.restore H).rank < fuel := enough
  exact same.trans (run_native Z A M word (shadowStop I i pub) fuel (s.restore H) v qty)

theorem finish_physical_closed (ec sc : ℕ) (s : Snapshot Shadow) (q : NativeReplay.Request)
    (handled : Receipt q) (env : s.envLeft ≤ ec) (side : s.sideLeft ≤ sc)
    (out : Notice (I.primitives i pub).MessageCipher) (closed : out ≠ .wait)
    (v : World Z A (R := R) i) :
    finishAt I i pub H fits Z A room ec sc (.pending s q) out (mem v) =
      accept Z A M word ((applyNotice I i pub s q out).restore H) v := by
  apply closed_physical_score I i pub H fits Z A room (2*ec+sc+2) _ _
    (updated_rank I i pub s q out ec sc env side)
  have done := (installed I i pub s q handled out).1
  cases out <;> first | exact done | contradiction

end EchoOT.NativeImplementation.Receiver
