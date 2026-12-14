import QromOT.Efficiency.Honest.ReadBatch

/-! Lower a complete source program by lowering its actual primitive requests. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTReadWord

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq SessionRouting GlobalLayout BasisGates CertifiedSimLower HonestQPTInstall
open Turing.MultiTapeTM ComputableInPolyTime DepWordInterface

variable {P : Params} {Sid : Type} [Session Sid]

theorem lower_source {α : Type} (sid : Sid) (i : Fin 2) (limit : ℕ) (k : ℕ)
    (code : ReceiverHonestProgram.Code P α) :
    let pos : WirePos (ReceiverReal.Reg P Sid ⊕ Empty) := WirePos.frame
      ⟨Fin.val,Fin.val_injective⟩ 0 (Equiv.equivOfIsEmpty Empty (Fin 0))
    qLowerWith ((CertifiedSetupWords.words (fun _ => P) sid).atParam k) (CertifiedSetupWords.lend (P := P) (Sid := Sid) k)
      pos limit (ProbOracleComp.simulate (fun a => ProbOracleComp.simulate (replace load)
        (installedInterpret sid i a)) code) =
      ProbOracleComp.simulate (rawInterpret P sid i limit) code := by
  dsimp only
  induction code using ProbOracleComp.induction with
  | pure a => simp
  | sample_bind n next ih =>
    simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample,qLowerWith_bind,qLowerWith_sample]
    exact bind_congr ih
  | query_bind u next ih =>
    simp only [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query,qLowerWith_bind]
    exact bind_congr ih

end QromOT.BatchOT.Global.HonestQPTReadWord
