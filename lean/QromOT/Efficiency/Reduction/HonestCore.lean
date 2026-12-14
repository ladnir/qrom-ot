import QromOT.Efficiency.Reduction.HonestDense

namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.QMachine.Parallel RoutedOracle
open QromOT.BatchOTq QromOT.BatchOTq.Compact QromOT.BatchOT.FS
open QromOT.BatchOTq.Receiver.Rows

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {P : Params} [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

noncomputable def fixedGroupedCore (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (t : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) :=
  { PassiveReduction.grouped encS keyS H (pure ch) κ with
    init := do
      let s ← (PassiveReduction.controller encS keyS H).init
      pure (s, (t.main,t.bind), ch) }

/-- Regroup the transparent constant key port and the two fixed mathematical tables.
The resulting handles are those used by the checked passive reducer. -/
theorem denseHonestCore_grouped (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (H : RowHiding P) (t : FixedTables.Tables P) (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) :
    RunEq ((denseHonestCore encS keyS H t).comp (readOnlyInput (ι := Sender.KeyQ) ch))
      (fixedGroupedCore encS keyS H t ch κ) := by
  let A := PassiveReduction.controller encS keyS H
  let B := keepRight (denseCore t) (fun _ : Sender.KeyQ => Empty) (Sender.KeySpec P)
  let K := readOnlyInput (ι := Sender.KeyQ) ch
  intro W Ref α _ _ _ Y ρ
  refine (QMachine.run_comp_assoc A B K Y ρ).trans ?_
  rw [QMachine.run_eq_bind, QMachine.run_eq_bind]
  simp only [A, B, K, denseCore, frozen, fixedGroupedCore, PassiveReduction.grouped,
    readOnlyInput, QMachine.comp, QMachine.Parallel.keepRight, QMachine.Parallel.pair,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind]
  rfl

end QromOT.BatchOT.Global.CertifiedFixed
