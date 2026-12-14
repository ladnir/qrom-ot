import QromOT.Security.General.RealizationSender

/-! # Four-round realization with a parameter-dependent sender error

The simulator dispatches on the static corruption set. The two reductions to the
key game have distinct call budgets. The primitive switch below transfers both
budgets and their individual advantages to a decision game.
-/
noncomputable section
namespace QromOT.BatchOT.General.Realization
open QromOT.BatchOT.FS QromOT.BatchOTq Cslib Cslib.Quantum Cslib.Crypto CorruptSender
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open OracleComp (IsQueryBounded)
variable {P : Params}

structure LocalBounds (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : SimConfig P) (H : Receiver.Rows.RowHiding P) (r : ℝ) (ck ce : ℕ) : Prop where
  keyLaw : keyS.eval = P.keyLaw
  encLaw : encS.eval = P.encLaw
  keyBudget : IsQueryBounded keyS ck
  encBudget : IsQueryBounded encS ce
  format : Passive.HonestFormat P
  tails : Passive.BothTails P H
  pad : ∀ x : P.Pad, x + x = 0
  rows : ∀ i, i ∈ cfg.rows
  solver : cfg.solve.Correct
  rank_nonneg : 0 ≤ r
  rank : RankBound P r

structure ProfileBounds (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (cfg : SimConfig P) (H : Receiver.Rows.RowHiding P) (ε : ℕ → ℝ) (r : ℝ) (ck ce : ℕ) : Prop
    extends LocalBounds encS keyS cfg H r ck ce where
  loss_nonneg : ∀ q, 0 ≤ ε q
  firstCheck : ∀ n k, StructuralBound P ε
    (fun T _ => structuralMark (SenderSim.programmed n k T) (fun _ => Function.curry k))
    (SenderSim.programmed n k)

end QromOT.BatchOT.General.Realization
