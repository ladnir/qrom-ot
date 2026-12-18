import QromOT.Grouped.Certified.Sender.CertificateAux.Routed

/-! # X4m2 (eval branch): the evaluation activation is polynomial time

The evaluation request issues the compiled gate of the decoded state's parameter
(`step_eval`). This is the guarded issue at the decoded table view and rows
(`view_guarded_ppt`, from `view_ppt` and `rows_ppt`), followed by the empty reply and the
normalized state word (`norm_ppt`). It mirrors the binary `senderEval_ppt`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedGate
open QromOT.BatchOT.Global.CertifiedPrefix (closedWords emptyLend)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits encBool delimit undelimit dropDelimited)
open FS.Seeded FS.Growing Direct Gate SenderMachine

variable {Sid : Type} [Global.Session Sid]

section Input
variable [DecidableEq Sid] (G : GateCircuit Sid) (sid : Sid) (w : Polynomial ℕ)
  {AQ AR : ℕ → Type} {LA : (k : ℕ) → ℕ → AQ k → Type}
  (external : Presentation (fun k => LA k k) (fun k => netSpec (AQ k) (AR k)))
  {X : Type} {enc : X ↪ List Bool} {p : X → PPTParam 0} {r s : X → List Bool}
  (hk : ComputableInPolyTime (fun x => (p x).secParam) enc encUnary)
  (hs : ComputableInPolyTime s enc encBits) (W : SenderWords Sid)
include hk hs W

/-- **The evaluation activation is polynomial time.** -/
theorem eval_ppt :
    IsOraclePPTOn (Operation := DeviceOperation ⊕ Empty) enc (encProd encBits encBits)
      (fun x => step G sid w external (p x) (.inr false, r x) (s x)) := by
  have h := view_guarded_ppt G sid w (f := fun x => (stateDecode Sid (p x).secParam (s x)).view sid)
    (view_ppt hk hs W sid) (rows_ppt hk hs W) WordInterface.empty (emptyLend 0)
    (fun x => (p x).replyBound)
  have keep := norm_ppt (Sid := Sid) hk hs
  refine (h.map_with (f := fun x _ => (([] : List Bool),
      stateEnc Sid (p x).secParam (stateDecode Sid (p x).secParam (s x))))
    (output := encProd encBits encBits) ((const []).prod (keep.comp (fst enc encUnit)))).of_eq ?_
  intro x
  exact (step_eval G sid w external (p x) (r x) (s x)).symm

end Input

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderCert
