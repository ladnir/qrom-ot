import EchoOT.BatchOT.Global.M6DeckKit
import EchoOT.BatchOT.Global.M6DeckHonestRun

/-! # Elementary operations on every state of both reduction machines -/
noncomputable section
namespace EchoOT.BatchOT.Global.M6Fixed
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq EchoOT.BatchOT.FS EchoOT.BatchOTq.Receiver.Rows
open AuthenticatedLayout AuthReceiverReplay SessionRouting M6Hash
set_option backward.isDefEq.respectTransparency false

variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]
  [Nonempty P.Seed] [Nonempty P.OutSeed]

theorem senderWith_elementary (sid : Sid) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (tables : KeyMemory.Coins P → Sid → FixedTables.Tables P)
    (D : SenderPlan P Sid) (b : ℕ) (q) (s : DirectState P Sid) :
    OracleComp.QueriesSatisfy IsElementaryReq
      (((senderWith sid keyS κ tables D b).handle q).run s) := by
  rcases q with (⟨i,y⟩ | _ | req) | ⟨origin,_ | ws⟩
  · exact .pure _
  · exact .pure _
  · exact .pure _
  · exact .bind (M6Gate.Plan.elementary _ _) fun _ => .pure _
  · exact .pure _

variable [Nonempty P.Table] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

theorem honestClean_elementary (H : RowHiding P) (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (base : FixedTables.Tables P) (foreign : Sid → FixedTables.Tables P)
    (ch : CorruptSender.Lattice.Challenge P) (κ : ℕ) (D : HonestPlan P Sid) (b : ℕ)
    (q) (s : HonestDirectState H Sid) :
    OracleComp.QueriesSatisfy IsElementaryReq
      (((honestClean H sid encS keyS base foreign ch κ D b).handle q).run s) := by
  rcases q with (⟨i,y⟩ | _ | req) | ⟨origin,_ | ws⟩
  · exact .pure _
  · exact .pure _
  · apply OracleComp.QueriesSatisfy.bind (queriesSatisfy_isElementaryReq_sample _)
    intro a
    exact .bind (queriesSatisfy_isElementaryReq_sample _) fun _ => .pure _
  · apply OracleComp.QueriesSatisfy.bind (queriesSatisfy_isElementaryReq_sample _)
    intro a
    exact .bind (M6Gate.Plan.elementary _ _) fun _ => .pure _
  · rcases origin with _ | _ | ⟨i,_ | _⟩ <;> try exact .pure _
    by_cases h : i = sid
    · simp only [honestClean,StateT.run,h,ite_true]
      exact .pure _
    cases ws with
    | nil =>
      simp only [honestClean,StateT.run,ite_eq_right h]
      exact .pure _
    | cons a as =>
      simp only [honestClean,StateT.run,ite_eq_right h]
      exact .bind (queriesSatisfy_isElementaryReq_sample _) fun _ => .pure _

end EchoOT.BatchOT.Global.M6Fixed
