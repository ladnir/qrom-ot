module

public import EchoOT.InteractiveSenderWarm
import all EchoOT.InteractiveSender
import all EchoOT.InteractiveSenderWarm
import all EchoOT.NativeSenderIdealSync
import all EchoOT.NativeSenderIdealReplay
import all EchoOT.NativeSenderIdealWindow
import all EchoOT.NativeSenderReceiptNative
import all EchoOT.NativeSenderIdealCursor
import all EchoOT.NativePreludeCut
import all EchoOT.HonestSimulationContext
import all EchoOT.NativeReplay
import all EchoOT.Ideal
import all EchoOT.Execution
import all EchoOT.LocalUC

/-! Delay the private launch until the next live handoff, preserving all earlier environment turns. -/

public section
namespace EchoOT.InteractiveSender

open LocalUC PackedInstance NativeReplay HonestSimulation NativeSenderIdealReplay NativeVirtualPrelude NativeVirtualCoupling
open NativeSenderIdealTiming
open scoped Classical
attribute [local instance] Parameters.prime

variable (p : Parameters) {Q V Proof PC SC Pad : ℕ → Type}
  [∀ j, DecidableEq (Q j)] [∀ j, Fintype (V j)] [∀ j, Nonempty (V j)]
  (B : Backend p Q V Proof PC SC) (D : ProofDomains.Family p.Keys Q V Pad)
  (ports : Ports p B D) (i : ℕ) (A : p.Matrix i)

local notation "I" => instanceAt p B D ports
local notation "Pr" => primitives p B i A
local notation "X" => State p B i A

def chosenState (s : SenderBeforeChoice.St Pr) (b : Bool) : X :=
  (beforeState p B i A s,chosen Pr b)

variable (tape : SenderMachine.Tape (primitives p B i A))

local notation "M" => roleEndpoint p B D ports i A tape
local notation "N" => handoffEndpoint (I) i A

set_option backward.isDefEq.respectTransparency false in
private theorem window_environment (s : SenderBeforeChoice.St Pr) (b : Bool) (H : D.oracle.Table i)
    (u : Cursor D.oracle i Unit) (a : EnvAction) :
    envStep (M H) (cursorMap (fun _ => chosenState p B i A s b) u) a =
      mapProgress (fun _ => chosenState p B i A s b) (envStep (N) u a) := by
  cases a with
  | output | send | invalid => simp only [envStep,mapProgress,acknowledge,cursorMap]
  | party j w =>
    have codes : (M H).partyInput = (N).partyInput := rfl
    simp only [envStep,routeWord]
    cases read : (N).partyInput.decode w with
    | none => rw [codes,read]; simp only [mapProgress,acknowledge,cursorMap]
    | some input =>
      rw [codes,read]
      simp only [call,cursorMap,mapProgress]
      change Ideal.Input (Pr).Message at input
      fin_cases j <;> cases input <;> rfl

private theorem window_noLiveSide (u : Cursor D.oracle i Unit) (a : EnvAction) (t : Cursor D.oracle i Unit)
    (before : u.next = .environment ∨ u.sideLeft = 0) (off : beforeHandoff i u (.environment a) = false)
    (moved : envStep (N) u a = .resume t) : t.next = .environment ∨ t.sideLeft = 0 := by
  cases a with
  | output => cases moved
  | invalid => cases moved; exact before
  | send w =>
    cases moved
    exact Or.inr (by simpa [beforeHandoff,handoffRequest] using off)
  | party j w =>
    cases moved
    unfold routeWord
    split
    · exact before
    · exact before

theorem window_env_table (u : Cursor D.oracle i Unit) (a : EnvAction) (t : Cursor D.oracle i Unit)
    (moved : envStep (N) u a = .resume t) : t.table = u.table := by
  cases a with
  | output => cases moved
  | invalid | send => cases moved; rfl
  | party j w =>
    cases moved
    unfold routeWord
    split <;> rfl

variable (Z Adv : Controller D.oracle) {R : Type} [Fintype R]

/-- Before any live side handoff, the two roles differ only by their
private launches. Poll, repeated choice, side exhaustion and every
environment query use the actual native cursor and retained state. -/
theorem window_cut (s : SenderBeforeChoice.St Pr) (b : Bool) (F : D.oracle.Table i)
    (u : Cursor D.oracle i Unit) (waiting : u.next = .environment ∨ u.sideLeft = 0)
    (v : World Z Adv (R := R) i) :
    (NativeReplay.compile Z Adv (N) ((I).publicWord i {0} A) (beforeHandoff i) u).score
      (fillCut Z Adv (M F) (InteractiveSender.side p B D ports i A tape) (synchronize p B D i A tape)
        ((I).publicWord i {0} A) (fun _ => chosenState p B i A s b)) v =
      NativeVirtualPrelude.accept Z Adv (M F) (InteractiveSender.side p B D ports i A tape) (synchronize p B D i A tape)
        ((I).publicWord i {0} A) (cursorMap (fun _ => chosenState p B i A s b) u) v := by
  apply cutScore _ _ _ _ _ _ _ _ _ (fun u => u.next = .environment ∨ u.sideLeft = 0)
  · intro u valid who live
    cases ((valid.resolve_right live).symm.trans who)
  · exact fun u a _ _ => window_environment p B D ports i A tape s b F u a
  · exact window_noLiveSide p B D ports i A
  · intro u a _ off
    cases off
  · intro u a _ off
    cases off
  · exact fun _ _ => Or.inl rfl
  · exact waiting
  · exact Nat.lt_succ_self _

theorem window_valid (u : Cursor D.oracle i Unit) (waiting : u.next = .environment ∨ u.sideLeft = 0) :
    (NativeReplay.compile (R := R) Z Adv (N) ((I).publicWord i {0} A) (beforeHandoff i) u).every
      (fun leaf => match leaf with
       | .pending t q => ∃ w, q = .environment (.send w) ∧ t.sideLeft ≠ 0 ∧ t.table = u.table
       | _ => True) := by
  let live (t : Cursor D.oracle i Unit) := (t.next = .environment ∨ t.sideLeft = 0) ∧ t.table = u.table
  have prior := pending_valid (R := R) Z Adv ((I).publicWord i {0} A) (N) (beforeHandoff i) live
    (fun s a t h off moved => ⟨window_noLiveSide p B D ports i A s a t h.1 off moved,
      (window_env_table p B D ports i A s a t moved).trans h.2⟩)
    (fun s a _ impossible => by cases impossible) (fun s h => ⟨Or.inl rfl,h.2⟩) (u.rank+1) u ⟨waiting,rfl⟩
  change (NativeReplay.compile (R := R) Z Adv (N) ((I).publicWord i {0} A) (beforeHandoff i) u).every _ at prior
  generalize NativeReplay.compile (R := R) Z Adv (N) ((I).publicWord i {0} A) (beforeHandoff i) u = T at prior ⊢
  induction T with
  | leaf x =>
    cases x with
    | exhausted | output => trivial
    | pending s q =>
      obtain ⟨⟨safe,table⟩,stop,entry⟩ := prior
      cases q with
      | side a =>
        obtain ⟨who,clock⟩ := entry
        exact (clock (safe.resolve_left (by rw [who]; decide))).elim
      | environment a =>
        cases a with
        | send w =>
          refine ⟨w,rfl,?_,table⟩
          simpa [beforeHandoff,handoffRequest] using stop
        | _ => cases stop
  | observe _ _ _ ih => exact fun o => ih o (prior o)

include ports in
set_option backward.isDefEq.respectTransparency false in
theorem synchronize_launch_exact (s : SenderBeforeChoice.St Pr) (ρ : Tape p B i A) (b : Bool)
    (c : Cursor D.oracle i Unit) (different : (ρ false).opposite ≠ (ρ true).opposite) :
    let tape := labelledTape p B i A ρ
    let seeds := labelledSeeds p B i A ρ
    let ready := prepared (synchronize p B D i A tape) (cursorMap (fun _ => chosenState p B i A s b) c)
    let first := NativeSenderReceipt.first s tape.addresses
    ready.table = (D.tables i).symm (SenderLWE.labelledUpdate A (D.tables i c.table) seeds) ∧
      Related Pr tape b first ready.endpoint := by
  dsimp only
  let tape := labelledTape p B i A ρ
  let live := cursorMap (fun _ => chosen Pr b) c
  have first := NativeSenderIdealReplay.first_handoff p B D ports i A b s ρ live rfl different
  dsimp only at first
  let phys := (NativeSenderIdealPorts.firstSync p B D ports i A tape (beforeState p B i A s)).run ((I).ideal i {0} A) live
  have exactProg := private_first_sync p B D ports i A tape live (beforeState p B i A s)
  dsimp only at exactProg
  change NativeSenderIdealPorts.project D i (I) A phys =
    (SenderMachine.sync (A := Q i) (V := V i) Pr tape (beforeState p B i A s)).run
      (D.tables i c.table) (chosen Pr b) at exactProg
  simp only [synchronize,prepared,cursorMap,chosenState]
  rw [← exactProg]
  exact ⟨congrArg (D.tables i).symm first.1,first.2⟩

variable (ρ : Real.Branches (Real.ReceiverTape (primitives p B i A)))

local notation "T" => labelledTape p B i A ρ
local notation "S" => InteractiveSender.side p B D ports i A (T)
local notation "Prelude" => synchronize p B D i A (T)
local notation "Public" => LocalUC.Instance.publicWord (I) i {0} A

/-- At a real mailbox handoff, the subsequent coherent wrapped turn reads
the exact labelled table. Both continuations see the same residual. -/
theorem handoff_active (s : SenderBeforeChoice.St Pr) (b : Bool) (H : D.oracle.Table i)
    (u : Cursor D.oracle i Unit) (w : Word) (active : u.sideLeft ≠ 0)
    (different : (ρ false).opposite ≠ (ρ true).opposite) (v : World Z Adv (R := R) i) :
    let G := (D.tables i).symm (SenderLWE.labelledUpdate A (D.tables i u.table) (labelledSeeds p B i A ρ))
    let old := roleEndpoint p B D ports i A (T) H
    let repl := extractedEndpoint p B D ports i A (T) G b
    fillCut Z Adv old (S) (Prelude) (Public) (fun _ => chosenState p B i A s b) (.pending u (.environment (.send w))) v =
      NativeReplay.native Z Adv repl (Public)
        (.pending (cursorMap (fun _ => NativeSenderReceipt.first s (T).addresses) {u with table := G}) (.environment (.send w))) v := by
  dsimp only
  let G := (D.tables i).symm (SenderLWE.labelledUpdate A (D.tables i u.table) (labelledSeeds p B i A ρ))
  let start : Cursor D.oracle i Unit := {u with next := .side, mail := .message w, envLeft := u.envLeft-1}
  let cold := cursorMap (fun _ => chosenState p B i A s b) start
  let warm := prepared (Prelude) cold
  let old := roleEndpoint p B D ports i A (T) H
  let repl := extractedEndpoint p B D ports i A (T) G b
  have first := synchronize_launch_exact p B D ports i A s ρ b start different
  dsimp only at first
  change warm.table = G ∧ Related Pr (T) b (NativeSenderReceipt.first s (T).addresses) warm.endpoint at first
  let C : Coupled Pr (T) b := ⟨NativeSenderReceipt.first s (T).addresses,warm.endpoint,first.2⟩
  let run := cursorMap (fun _ => C) warm
  have there : cursorMap Coupled.role run = warm := by
    simp only [run,C,cursorMap]
  have reachesShadow : cursorMap Coupled.shadow run =
      cursorMap (fun _ => NativeSenderReceipt.first s (T).addresses) {start with table := G} := by
    change cursorMap (fun _ => NativeSenderReceipt.first s (T).addresses) {start with table := warm.table} = _
    rw [first.1]
  have settled : prepared (Prelude) warm = warm :=
    warm_ready p B D i A (T) G b warm ⟨first.1,_,first.2⟩
  have resume := after_launch_accept p B D ports i A (T) G b Z Adv H run first.1 v
  rw [there,reachesShadow] at resume
  change NativeVirtualPrelude.accept Z Adv old (S) (Prelude) (Public) cold v =
    LocalUC.accept Z Adv repl (Public)
      (cursorMap (fun _ => NativeSenderReceipt.first s (T).addresses) {start with table := G}) v
  rw [accept_prepared Z Adv old (S) (Prelude) (Public) cold v rfl active settled]
  exact resume

end EchoOT.InteractiveSender
