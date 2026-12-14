import EchoOT.BatchOT.Global.OTFoldReal
import EchoOT.BatchOT.Global.OTRealStock
import EchoOT.BatchOT.Global.ReceiverIdealExecution

/-! # Exact global OT simulation when both parties are corrupt -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.OTBoth
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOTq GlobalLayout Programmable
open ReceiverRuntime (Schedule)
variable {P : Params} {Sid : Type} [Session Sid] [DecidableEq Sid]

abbrev Mail (P : Params) := Option (FS.Message P) × Option (FS.Message P)
def mail (q : Schedule P) (s : Mail P) : Option (FS.Message P) × Mail P :=
  match q with
  | .read i => (if i = 0 then s.1 else s.2,s)
  | .inject i m => (none,if i = 0 then (some m,s.2) else (s.1,some m))
  | .deliver _ => (none,s)

/-- The simulator retains only the two last injected packets. All public
quantum queries pass directly to the shared evaluator. -/
def relay (P : Params) (Sid : Type) [Session Sid] : OTSimulator.Relay (P := P) (Sid := Sid) where
  Reg _ := ReceiverRuntime.Reg P Sid
  machine _ _ := {
    State := Mail P
    init := pure (none,none)
    handle := fun q s => pure (mail q s) }

def embed (st : OTReal.Local P) (s : Mail P) : OTReal.Local P :=
  {st with sender.fromSender := s.1, sender.fromReceiver := s.2}

variable [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

abbrev ideal (sid : Sid) (κ : ℕ) := ReceiverActivation.publicView
  (qgExecMachine (canonicalSetup P Sid) (OTEndpoint.endpoint (addressBits P Sid) (answerBits P) sid)
    (SetupPorts.liftAdversary (ControlL := fun _ => ControlLend P Sid) (ControlSpec := ControlSpec P Sid)
      (relay P Sid)) κ Finset.univ)

abbrev real (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ) :=
  OTReal.fullStock sid encS keyS κ Finset.univ

def mapIdeal (bank : Sid → FixedTables.Tables P) (s : Mail P) :
    (Mail P × BatchState P) × State P Sid := ((s,{}),{tables := bank})

def mapReal (bank : Sid → FixedTables.Tables P) (st : OTReal.Local P) (s : Mail P) :
    (Unit × OTReal.Local P) × (Sid → FixedTables.Tables P) := (((),embed st s),bank)

omit [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem ideal_party (sid : Sid) (κ : ℕ) (bank : Sid → FixedTables.Tables P)
    (i : Fin 2) (x : BatchInput P) (s : Mail P) :
    (((ideal sid κ).handle (.inl (.inl (i,x)))).run (mapIdeal bank s)) = pure (none,mapIdeal bank s) := by
  fin_cases i <;> rfl

omit [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] in
theorem ideal_net (sid : Sid) (κ : ℕ) (bank : Sid → FixedTables.Tables P) (q : Schedule P) (s : Mail P) :
    (((ideal sid κ).handle (.inl (.inr q))).run (mapIdeal bank s)) =
      pure ((mail q s).1,mapIdeal bank (mail q s).2) := rfl

omit [DecidableEq Sid] in
theorem real_party (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (bank : Sid → FixedTables.Tables P) (st : OTReal.Local P) (s : Mail P) (i : Fin 2) (x : BatchInput P) :
    (((real sid encS keyS κ).handle (.inl (.inl (i,x)))).run (mapReal bank st s)) =
      pure (none,mapReal bank st s) := by
  fin_cases i <;> rfl

omit [DecidableEq Sid] in
theorem real_net (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (κ : ℕ)
    (bank : Sid → FixedTables.Tables P) (st : OTReal.Local P) (s : Mail P) (q : Schedule P) :
    (((real sid encS keyS κ).handle (.inl (.inr q))).run (mapReal bank st s)) =
      pure ((mail q s).1,mapReal bank st (mail q s).2) := by
  cases q with
  | read i | deliver i | inject i _ => fin_cases i <;> rfl

end EchoOT.BatchOT.Global.OTBoth
