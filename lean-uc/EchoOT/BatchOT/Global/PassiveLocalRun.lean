import EchoOT.BatchOT.Global.PassiveLocalKernel
import EchoOT.BatchOT.Global.PassiveLocal

/-! # Exact passive ideal FS execution for the compiled caller -/
noncomputable section
namespace EchoOT.BatchOT.Global.PassiveLocal
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq Compact FixedTables Programmable
variable {P : Params} {W Ref α : Type} [Wires W] [Fintype Ref] [DecidableEq Ref]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

theorem fixed_run (encS : ProbComp P.EncCoins) (H : Receiver.Rows.RowHiding P) (κ : ℕ)
    (Y : ProbOracleComp (ReceiverWide.Target P W) α) (ψ : DeviceState (Wires.card W) Ref Unit)
    (T : Tables P) (v : Compact.PassiveView P) :
    (ProbOracleComp.runWith (QMachine.closedCall (PassiveView.raw encS H κ) W Ref) Y
      (represent T v none {}, zeroExtend ψ (Wires.card (Empty ⊕ (Empty ⊕ Empty))))).map Prod.fst =
    (ProbOracleComp.runWith (PassiveFlat.act (effective T v)) Y ((⟨v,.keys⟩,{}),ψ)).map Prod.fst := by
  apply PassiveLocalKernel.program (PassiveView.raw encS H κ) (represent T) v (effective T v)
  · exact fun i x p f => party encS H κ i x T v p f
  · exact fun i x p f => routed encS H κ i x T v p f
  · intro h p f
    cases h with
    | main => exact hash encS H κ .main T v p f
    | bind => exact hash encS H κ .bind T v p f
    | first => exact hash encS H κ .first T v p f
    | challenge => exact hash encS H κ .challenge T v p f
  · intro q p f
    cases q with
    | read i => exact schedule encS H κ (.read i) T v p f
    | inject i m => exact schedule encS H κ (.inject i m) T v p f
    | deliver i => exact schedule encS H κ (.deliver i) T v p f

end EchoOT.BatchOT.Global.PassiveLocal
