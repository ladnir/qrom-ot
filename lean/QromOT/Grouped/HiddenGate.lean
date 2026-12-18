module

public import QromOT.Grouped.Chosen
public import QromOT.Grouped.DelayedBank

/-! # One quantum comparison for the unused tag and output cells -/

@[expose] public noncomputable section
namespace QromOT.BatchOT.Grouped.Shape.Hidden

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq.Receiver.HiddenSpike
open PadSwap (Word)
open scoped Classical

variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid]

/-- The output positions become active only after the correction is known.
The table can already contain the programmed packet digest. -/
structure View (S : Shape P) where
  table : S.Table
  sender : S.Sender
  noise : Noise P
  final : Option (Correction P × Masks P)

variable (v : View S) (δ : Odd P)

def edited : S.Table :=
  let T := embedded v.table v.sender.base δ v.noise
  match v.final with
  | none => T
  | some (u,pads) => (outputs v.sender δ u).write T pads

def marks : Set S.Address :=
  Set.range (tagCells v.table v.sender.base δ).cell ∪
    match v.final with
    | none => ∅
    | some (u,_) => Set.range (outputs v.sender δ u).cell

/-- In both address spaces, the hidden difference is obtained by adding
the base mixture to the label named in the oracle query. -/
def index : S.Address → P.L
  | ⟨.tag,η,c,j,_,x⟩ => x + checksAt v.table v.sender.base (η,c,j)
  | ⟨.output,_,j,_,x⟩ =>
    match v.final with
    | some (u,_) => x + z v.sender u j
    | none => 0
  | _ => 0

theorem index_eq (x : S.Address) (h : x ∈ marks v δ) : index v x = δ.val := by
  rcases h with (⟨q,rfl⟩ | h)
  · simp [tagCells,tagCellsFor,opposite,index]
    rw [add_right_comm,add_self_eq_zero_of_zmod2,zero_add]
  · cases he : v.final with
    | none => rw [he] at h; exact False.elim h
    | some p =>
      obtain ⟨u,pads⟩ := p
      rw [he] at h
      obtain ⟨j,rfl⟩ := h
      simp [outputs,other,index,he]
      rw [add_right_comm,add_self_eq_zero_of_zmod2,zero_add]

theorem disjoint : Pairwise (Function.onFun Disjoint (marks v)) := by
  intro n m hn
  exact Set.disjoint_left.mpr fun {x} hx hy =>
    hn (Subtype.ext ((index_eq v n x hx).symm.trans (index_eq v m x hy)))

theorem off (x : S.Address) (hx : x ∉ marks v δ) : edited v δ x = v.table x := by
  have e : embedded v.table v.sender.base δ v.noise x = v.table x :=
    Slice.miss _ _ _ (fun i h => hx (Or.inl ⟨i,h⟩))
  unfold edited
  cases he : v.final with
  | none => exact e
  | some p =>
    obtain ⟨u,pads⟩ := p
    exact (Slice.miss _ _ _ (fun i h => hx (Or.inr (by rw [he]; exact ⟨i,h⟩)))).trans e

variable (E : S.Encoding Sid) (sid : Sid)

def layer : Delayed.Patch (Odd P) E.address.width E.width :=
  E.patch sid v.table (edited v) (marks v) (disjoint v) (off v)

/-- All classical transitions are common. The view, including the current
matrix, salt, and responses in other sessions, can change after every call. -/
theorem coupled {X I : Type} {Reply : I → Type} (view : X → View S)
    (rest : X → Word E.address.width → Word E.width)
    (step : (i : I) → X → Reply i × X) (init : ProbComp (Bool × Odd P × X)) :
    (core (fun n x => (layer (view x) E sid).after n (rest x))
      (fun x => (layer (view x) E sid).before (rest x))
      (fun (_ : X) (_ : Word 0) => (0 : Word 0)) step init).HandlerCoupled 2
        CoreR (CorePort.cost (ι := I)) :=
  core_handlerCoupled _ _ _ _ _ (fun x => (layer (view x) E sid).cells)
    (fun x => (layer (view x) E sid).unique)
    (fun x => (layer (view x) E sid).off (rest x))

theorem hidden_bound [Nonempty (Odd P)] {X I : Type} {Reply : I → Type}
    (view : X → View S) (rest : X → Word E.address.width → Word E.width)
    (step : (i : I) → X → Reply i × X)
    {W R : Type} [Wires W] [Fintype R] [DecidableEq R]
    (Z : ProbOracleComp (QPorts W (CorePort.lend E.address.width E.width 0 0)
      (CorePort.reply Reply)) Bool) {Q : ℕ}
    (cost : OracleComp.IsCostBounded (portCost (CorePort.cost (ι := I))) Z Q)
    (μ : PMF X) (init : Bool → ProbComp (Bool × Odd P × X))
    (law : ∀ b, (init b).eval = μ.bind fun x =>
      (Cslib.Probability.PMF.uniformOfFintype (Odd P)).map fun n => (b,n,x))
    (ρ : DeviceState (Wires.card W) R Unit) :
    let M := fun b => core (fun n x => (layer (view x) E sid).after n (rest x))
      (fun x => (layer (view x) E sid).before (rest x))
      (fun (_ : X) (_ : Word 0) => (0 : Word 0)) step (init b)
    |((M true).run Z ρ true).toReal - ((M false).run Z ρ true).toReal| ≤
      Q * 2 / √(Fintype.card (Odd P)) := by
  have h := QMachine.abs_sub_run_withInit_le
    (coupled E sid view rest step (init true)) zero_le_two Z cost μ
    (fun x n => (true,n,x)) (fun x n => (false,n,x))
    (fun x => ⟨x,fun _ => ⟨rfl,rfl⟩⟩) (init true) (init false) (law true) (law false) ρ {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at h
  exact h

end QromOT.BatchOT.Grouped.Shape.Hidden
