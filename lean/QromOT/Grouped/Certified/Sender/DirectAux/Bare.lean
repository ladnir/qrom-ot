import QromOT.Grouped.Certified.Sender.DirectAux.Machine
import QromOT.Global.Receiver.RealTrace
import QromOT.Global.Sender.WideFlat

/-! # X4d: the direct machine without a private register

`directBare` is `directOn` with the empty register. Its run is again the plain real run
(`bare_run`), so a clean gate machine with private scratch `Fin s` can be compared with it by
`CertifiedGate.run_pad` (the binary template `senderClean_run`), without going through the
endpoint register `E.RealW`.

The kernel of `play` is the closed call of `heldOn E sid C Empty` on the same state, the device
on `W ⊕ Empty` being the device on `W`.
-/

noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice.Certified.Direct

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (State)
open QromOT.BatchOTq QromOT.BatchOT.Global QromOT.BatchOT.Grouped.Shape
open QromOT.BatchOT.Grouped.Shape.Encoding
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

variable {P : Params} {S : Shape P} {Sid : Type} [DecidableEq Sid]
  (E : S.Encoding Sid) (sid : Sid) (C : Finset (Fin 2))
  {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]

omit [DecidableEq Sid] in
/-- A classical activation of a closed machine returns its reply and state and leaves the
device untouched. -/
theorem closedCall_pure {O : Type} [Wires O]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty E.XL (XR S Sid))
    (i : _) (e : E.XL i ↪ W) (s t : M.State) (r : XR S Sid i)
    (ρ : DeviceState (Wires.card (W ⊕ O)) Ref Unit)
    (h : ((M.handle i).run s) = pure (r, t)) :
    M.closedCall W Ref (.inr ⟨i, e⟩) (s, ρ) = PMF.pure (r, t, ρ) := by
  erw [QMachine.closedCall_inr, h, ProbOracleComp.simulate_pure, ProbOracleComp.runWith_pure,
    PMF.pure_map]

/-- The kernel of `play` for `plainReal` is the closed call of `heldOn … Empty`. -/
theorem heldBare_step (s₀ : S.Memory × State Sid S.Value) (q : _)
    (s : (S.Memory × State Sid S.Value) × Device W Ref) :
    (heldOn E sid C Empty s₀).closedCall W Ref q s = E.kernel (plainReal sid C S) W Ref q s := by
  rcases s with ⟨⟨st, g⟩, d⟩
  rcases q with op | ⟨(⟨i, x⟩ | j | q) | ⟨c, _ | ws⟩, e⟩
  · rw [QMachine.closedCall_inl]
    erw [SenderWideFlat.closed_empty op d]
    rfl
  · rw [closedCall_pure E (heldOn E sid C Empty s₀) (.inl (.inl (i, x))) e (st, g)
      ((party C i x st).2, g) (party C i x st).1 d rfl]
    simp only [Encoding.kernel, plainReal, PMF.pure_map]
  · rw [closedCall_pure E (heldOn E sid C Empty s₀) (.inl (.inr (.inl j))) e (st, g)
      (st, g) (.inl none) d rfl]
    simp only [Encoding.kernel, plainReal, PMF.pure_map]
  · rw [closedCall_pure E (heldOn E sid C Empty s₀) (.inl (.inr (.inr q))) e (st, g)
      ((networkAt (localTable sid g) C q st).2, g)
      (.inr (networkAt (localTable sid g) C q st).1) d rfl]
    simp only [Encoding.kernel, plainReal, PMF.pure_map]
  · rw [ReceiverReal.call_gate (heldOn E sid C Empty s₀) _ e (k := E.Width)
      (Function.Embedding.refl _) (xorGate (g.answer E.answer E.address.dec)) (st, g) () d rfl]
    erw [SenderWideFlat.closed_empty]
    simp only [Encoding.kernel, Function.Embedding.refl_trans]
    rfl
  · rw [closedCall_pure E (heldOn E sid C Empty s₀) (.inr (c, .program ws)) e (st, g)
      (st, (g.program c ws).2) (g.program c ws).1 d rfl]
    simp only [Encoding.kernel, plainReal]

theorem heldBare_run (s₀ : S.Memory × State Sid S.Value) (Y : E.CallerProgram W α)
    (ρ : Device W Ref) :
    (heldOn E sid C Empty s₀).run Y ρ = E.play (plainReal sid C S) (PMF.pure s₀) Y ρ := by
  rw [QMachine.run_eq_closedCall]
  have hi : (heldOn E sid C Empty s₀).init.eval = PMF.pure s₀ := ProbComp.eval_pure _
  erw [hi, PMF.pure_bind, ReceiverIndependentProgramming.zeroExtend_none]
  unfold play
  rw [PMF.pure_bind]
  have hk : (heldOn E sid C Empty s₀).closedCall W Ref = E.kernel (plainReal sid C S) W Ref :=
    funext fun q => funext fun s => heldBare_step E sid C s₀ q s
  erw [hk]
  rfl

/-- **X4d without a private register**: the run of `directBare` is the plain real run. -/
theorem bare_run (base : Base S Sid) (m : S.Memory) (Y : E.CallerProgram W α)
    (ρ : Device W Ref) :
    E.play (plainReal sid C S) (PMF.pure (m, CacheList.state base [])) Y ρ =
      (directBare E sid C base m).run Y ρ :=
  ((direct_held E sid C Empty base m Y ρ).trans (heldBare_run E sid C _ Y ρ)).symm

/-- The endpoint and the register-free direct machine have the same run. -/
theorem bare_direct (base : Base S Sid) (m : S.Memory) (Y : E.CallerProgram W α)
    (ρ : Device W Ref) :
    (directBare E sid C base m).run Y ρ = (directWith E sid C base m).run Y ρ :=
  (bare_run E sid C base m Y ρ).symm.trans (direct_run E sid C base m Y ρ)

end QromOT.BatchOT.Grouped.Lattice.Certified.Direct
