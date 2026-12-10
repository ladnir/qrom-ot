module

public import EchoOT.InteractiveSenderWindowRead
public import EchoOT.InteractiveSenderHandoff
public import EchoOT.InteractiveSenderTapeLaw
import all EchoOT.InteractiveSenderHandoff
import all EchoOT.InteractiveSenderWindowRead
import all EchoOT.NativeSenderIdealWindow
import all EchoOT.NativeSenderIdealWindowReplay
import all EchoOT.NativeSenderIdealCursor
import all EchoOT.NativeSenderIdealReplay
import all EchoOT.NativeSenderReceiptNative
import all EchoOT.NativeCutMap
import all EchoOT.NativeReplay
import all EchoOT.LocalUC

/-! The same handoff tree runs the eager extracted or the delayed actual simulator suffix. -/

public section
namespace EchoOT.InteractiveSender

open LocalUC PackedInstance Cslib.Quantum NativeReplay NativeSenderIdealReplay NativeSenderIdealTiming
open NativeVirtualPrelude NativeReplayActors NativeReplayScheduler HonestSimulation
open scoped BigOperators Classical
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : Ports p B D) (i : ℕ) (A : p.Matrix i)
  (Z Adv : Controller D.oracle) {R : Type} [Fintype R]
  (s : Snapshot (SenderBeforeChoice.Short (instanceAt p B D ports) i A)) (b : Bool)
  (tape : SenderMachine.Tape (primitives p B i A)) (G : D.oracle.Table i)

local notation "I" => instanceAt p B D ports
local notation "Pr" => primitives p B i A
local notation "N" => handoffEndpoint (I) i A
local notation "E" => extractedEndpoint p B D ports i A tape G b
local notation "word" => LocalUC.Instance.publicWord (I) i {0} A
local notation "Start" => handoffStart (I) i A s

private theorem score_congr_on {W L : Type} [Fintype W] (tree : Tree W L) (P : L → Prop)
    {f g : L → EuclideanSpace ℂ W → ℝ} (invariant : tree.every P) (eq : ∀ x, P x → ∀ v, f x v = g x v)
    (v : EuclideanSpace ℂ W) : tree.score f v = tree.score g v := by
  induction tree generalizing v with
  | leaf x => exact eq x invariant v
  | observe _ _ _ ih =>
    simp only [Tree.score]
    exact Finset.sum_congr rfl fun o _ => ih o (invariant o) _

set_option backward.isDefEq.respectTransparency false in
theorem eager_window_native (v : World Z Adv (R := R) i) :
    (NativeReplay.compile Z Adv (N) (word) (beforeHandoff i) ((Start).restore G)).score
      (fun leaf u => NativeReplay.native Z Adv (E) (word) (rebaseHandoff p B D ports i A s tape G leaf) u) v =
    LocalUC.accept Z Adv (E) (word) ((NativeSenderReceipt.firstSnapshot (I) i A s tape.addresses).restore G) v := by
  let f : Unit → NativeSenderReceipt.St Pr := fun _ => NativeSenderReceipt.first s.endpoint tape.addresses
  let root := (Start).restore G
  let stop : Cursor D.oracle i (NativeSenderReceipt.St Pr) → Request → Bool :=
    fun t q => beforeHandoff i (cursorMap (fun _ => ()) t) q
  let T := NativeReplay.compile (R := R) Z Adv (N) (word) (beforeHandoff i) root
  have exactTree : NativeReplay.run (R := R) Z Adv (E) (word) stop (root.rank+1) (cursorMap f root) =
      NativeCutMap.map (NativeCutMap.leafMap f) T := by
    apply NativeCutMap.run_map (E) (shortCommand (I) i A) f Z Adv
    · intro r q
      cases q <;> rfl
    · intro r q off cmd decoded
      obtain ⟨j,x,rfl⟩ := beforeHandoff_command (I) i A r q cmd off decoded
      change shadowRoute Pr tape (B.proofSystem i A) (D.tables i G) b (f ()) (.honestParty j x) = _
      fin_cases j <;> cases x <;> rfl
  have evaluated := NativeReplay.run_native Z Adv (E) (word) stop (root.rank+1) (cursorMap f root) v
    (by exact Nat.lt_succ_self root.rank)
  rw [exactTree,NativeCutMap.score_map] at evaluated
  have preserved : T.every (fun l => match l with | .pending u _ => u.table = G | _ => True) := by
    have valid := pending_valid (R := R) Z Adv (word) (N) (beforeHandoff i) (fun t => t.table = G)
      (fun r a t h _ moved => (window_env_table p B D ports i A r a t moved).trans h)
      (fun r a h off => by cases off) (fun _ h => h) (root.rank+1) root rfl
    change T.every _ at valid
    generalize T = tree at valid ⊢
    induction tree with
    | leaf l =>
      cases l with
      | exhausted | output => trivial
      | pending _ _ => exact valid.1
    | observe _ _ _ ih => exact fun x => ih x (valid x)
  refine (score_congr_on T _ preserved ?_ v).trans evaluated
  intro l valid u
  cases l with
  | exhausted | output => rfl
  | pending c q =>
    have table : c.table = G := valid
    change NativeReplay.native Z Adv (E) (word)
        (.pending (cursorMap f {c with table := G}) q) u =
      NativeReplay.native Z Adv (E) (word) (.pending (cursorMap f c) q) u
    cases c
    simp only [cursorMap] at table ⊢
    rw [table]

theorem delayed_window_native (ρ : Real.Branches (Real.ReceiverTape Pr)) (H : D.oracle.Table i)
    (waiting : s.next = .environment ∨ s.sideLeft = 0) (different : (ρ false).opposite ≠ (ρ true).opposite)
    (v : World Z Adv (R := R) i) :
    let tape := labelledTape p B i A ρ
    let G := (D.tables i).symm (SenderLWE.labelledUpdate A (D.tables i H) (labelledSeeds p B i A ρ))
    (NativeReplay.compile Z Adv (N) (word) (beforeHandoff i) ((Start).restore H)).score
      (fun leaf u => NativeReplay.native Z Adv (extractedEndpoint p B D ports i A tape G b) (word)
        (rebaseHandoff p B D ports i A s tape G leaf) u) v =
    NativeVirtualPrelude.accept Z Adv (roleEndpoint p B D ports i A tape H)
      (InteractiveSender.side p B D ports i A tape) (synchronize p B D i A tape) (word)
      (cursorMap (fun _ => chosenState p B i A s.endpoint b) ((Start).restore H)) v := by
  dsimp only
  let tape := labelledTape p B i A ρ
  let root := (Start).restore H
  let tree := NativeReplay.compile (R := R) Z Adv (N) (word) (beforeHandoff i) root
  have shape := window_valid (R := R) p B D ports i A Z Adv root waiting
  have score := window_cut p B D ports i A tape Z Adv s.endpoint b H root waiting v
  rw [← score]
  apply score_congr_on tree _ shape
  intro leaf valid u
  cases leaf with
  | exhausted | output => rfl
  | pending t q =>
    obtain ⟨w,rfl,active,table⟩ := valid
    have tab : t.table = H := table
    have exact := handoff_active p B D ports i A Z Adv ρ s.endpoint b H t w active different u
    rw [tab] at exact
    exact exact.symm

end EchoOT.InteractiveSender

namespace EchoOT.InteractiveSender

open LocalUC PackedInstance NativeSenderIdealReplay NativeSenderIdealTiming
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (i : ℕ) (A : p.Matrix i)

theorem refresh_table (base : Tape p B i A) (H : D.oracle.Table i) (xy : p.Keys i × p.Keys i) :
    let P := primitives p B i A
    let initial := labelledTape p B i A base
    let fresh := refreshAddresses p B i A base (SenderLWE.label false xy.1 xy.2)
    twoWrites D i H (SenderMachine.keys P initial false) (SenderMachine.keys P initial true) xy =
      SenderLWE.labelledUpdate A (D.tables i H) (labelledSeeds p B i A fresh) := by
  rfl

omit [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)] in
theorem refresh_tape (base : Tape p B i A) (xy : p.Keys i × p.Keys i) :
    addressTape p B i A (labelledTape p B i A base) xy =
      labelledTape p B i A (refreshAddresses p B i A base (SenderLWE.label false xy.1 xy.2)) := by
  rw [labelledTape_refresh]
  have address : (fun b : Bool => if b then xy.2 else xy.1) =
      SenderLWE.label false xy.1 xy.2 := by
    funext b
    cases b <;> rfl
  unfold addressTape
  rw [address]

end EchoOT.InteractiveSender
