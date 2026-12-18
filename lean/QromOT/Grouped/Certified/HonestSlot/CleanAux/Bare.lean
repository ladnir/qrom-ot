import QromOT.Grouped.Certified.HonestSlot.Spike
import QromOT.Grouped.Certified.Sender.DirectAux.Bare

/-! # X5g: the book machine without a private register

`bookBare E act x base` is the book machine `bookOn` (S4, `HonestSlot/Spike.lean`) with the empty
register, the form compared with a clean gate machine by `CertifiedGate.run_pad`. Its run is the
run of the endpoint `bookWith` (`book_bare`): both are the play of the classical model
`bookModel act` (the honest analogue of `Sender/DirectAux/Bare.lean`).
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Direct

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq QromOT.BatchOT.Global QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Grouped.Shape.Encoding
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid]
  (E : S.Encoding Sid) {X : Type}
  {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

/-- **The book machine without a private register.** -/
abbrev bookBare (act : Action S X) (x : X) (base : Base S Sid) :
    QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty E.XL (XR S Sid) :=
  bookOn E Empty act x base

/-- The kernel of `play` for `bookModel act` is the closed call of `bookHeld … Empty`. -/
theorem bookHeldBare_step (act : Action S X) (s₀ : X × State Sid S.Value) (q : _)
    (s : (X × State Sid S.Value) × Device W Ref) :
    (bookHeld E Empty act s₀).closedCall W Ref q s = E.kernel (bookModel act) W Ref q s := by
  rcases s with ⟨⟨y, g⟩, d⟩
  rcases q with op | ⟨i | ⟨c, _ | ws⟩, e⟩
  · rw [QMachine.closedCall_inl]
    erw [SenderWideFlat.closed_empty op d]
    rfl
  · rw [closedCall_pure E (bookHeld E Empty act s₀) (.inl i) e (y, g) ((act i y).2, g)
      (act i y).1 d rfl]
    simp only [Encoding.kernel, bookModel, PMF.pure_map]
  · rw [ReceiverReal.call_gate (bookHeld E Empty act s₀) _ e (k := E.Width)
      (Function.Embedding.refl _) (xorGate (g.answer E.answer E.address.dec)) (y, g) () d rfl]
    erw [SenderWideFlat.closed_empty]
    simp only [Encoding.kernel, Function.Embedding.refl_trans]
    rfl
  · rw [closedCall_pure E (bookHeld E Empty act s₀) (.inr (c, .program ws)) e (y, g)
      (y, (g.program c ws).2) (g.program c ws).1 d rfl]
    simp only [Encoding.kernel, bookModel]

theorem bookHeldBare_run (act : Action S X) (s₀ : X × State Sid S.Value)
    (Y : E.CallerProgram W α) (ρ : Device W Ref) :
    (bookHeld E Empty act s₀).run Y ρ = E.play (bookModel act) (PMF.pure s₀) Y ρ := by
  rw [QMachine.run_eq_closedCall]
  have hi : (bookHeld E Empty act s₀).init.eval = PMF.pure s₀ := ProbComp.eval_pure _
  erw [hi, PMF.pure_bind, ReceiverIndependentProgramming.zeroExtend_none]
  unfold play
  rw [PMF.pure_bind]
  have hk : (bookHeld E Empty act s₀).closedCall W Ref = E.kernel (bookModel act) W Ref :=
    funext fun q => funext fun s => bookHeldBare_step E act s₀ q s
  erw [hk]
  rfl

/-- **The book machine without a register runs as the book endpoint.** -/
theorem book_bare (act : Action S X) (x : X) (base : Base S Sid) (Y : E.CallerProgram W α)
    (ρ : Device W Ref) :
    (bookBare E act x base).run Y ρ = (bookWith E act x base).run Y ρ := by
  rw [book_held E Empty act x base Y ρ, bookHeldBare_run, book_held E E.RealW act x base Y ρ,
    bookHeld_run]

end QromOT.BatchOT.Grouped.Lattice.Certified.Direct
