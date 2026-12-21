import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Forwarding
import QromOT.Global.Receiver.Real
import QromOT.Global.Receiver.Runtime

/-! # The ideal adversary built from a real public-oracle adversary -/

noncomputable section
namespace QromOT.BatchOT.Global.ReceiverDummyIdeal
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq Programmable GlobalLayout
open ReceiverRuntime (Schedule)

section Ports
variable {n : ℕ} {In Out N R G : Type} {LG : G → Type} {GS : G → Type}
  {LP : Fin n × In → Type} {LN : N → Type} {LE : A → Type}
  {ES : A → Type} {V O : Type}

/-- A routed party request is refused. Network scheduling and public oracle
requests use exactly the wires lent by the calling adversary. -/
def cleanCall : (q : QOp V ⊕ (Σ j, Sum.elim (Sum.elim LP LN) LG j ↪ V)) →
    ProbOracleComp (QPorts V (Sum.elim LN LG) (netSpec N R ⊕ₒ GS))
      (QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (netSpec (RoutedNetQ n In N) (RoutedNetR Out R) ⊕ₒ GS) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (Sum.elim LN LG) (netSpec N R ⊕ₒ GS)) (.inl op)
  | .inr ⟨.inl (.inl _),_⟩ => pure (.inl none)
  | .inr ⟨.inl (.inr q),e⟩ => Sum.inr <$> ProbOracleComp.query
      (spec := QPorts V (Sum.elim LN LG) (netSpec N R ⊕ₒ GS)) (.inr ⟨.inl q,e⟩)
  | .inr ⟨.inr g,e⟩ => ProbOracleComp.query (spec := QPorts V (Sum.elim LN LG) (netSpec N R ⊕ₒ GS)) (.inr ⟨.inr g,e⟩)

def clean (M : QMachine O (Sum.elim (Sum.elim LP LN) LG)
      (netSpec (RoutedNetQ n In N) (RoutedNetR Out R) ⊕ₒ GS) LE ES) :
    QMachine O (Sum.elim LN LG) (netSpec N R ⊕ₒ GS) LE ES where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate cleanCall ((M.handle q).run s)

variable {C I : Type} {LC : C → Type} {CS : C → Type} {LI : I → Type} {IS : I → Type}

/-- Include a public client into an interface with an additional private
control type. Its own handler can call only the public setup branch. -/
def widen (M : QMachine O (Sum.elim LI LG) (IS ⊕ₒ GS) LE ES) :
    QMachine O (Sum.elim LI (Sum.elim LG LC)) (IS ⊕ₒ (GS ⊕ₒ CS)) LE ES where
  State := M.State
  init := M.init
  handle q s := ProbOracleComp.simulate SetupPorts.includePublic ((M.handle q).run s)

end Ports

variable {P : Params} {Sid AQ AR : Type} [Session Sid] {LA : ℕ → AQ → Type}

abbrev RealAdv := QGlobalExecAdversary 2 (BatchInput P) (OTOutput P.Output)
  (Schedule P) (Option (FS.Message P)) AQ AR (ReceiverReal.SetupL P Sid) PublicSpec
  (ReceiverReal.PL P) (ReceiverReal.NL P) LA

abbrev IdealAdv := QGlobalExecAdversary 2 (BatchInput P) (OTOutput P.Output)
  (ReceiverWrite.Back P) ReceiverWrite.Reply AQ AR (ReceiverReal.SetupL P Sid) PublicSpec
  (ReceiverReal.PL P) (ReceiverWrite.ClassicalL (ReceiverWrite.Back P)) LA

abbrev fullOuter (A : RealAdv (P := P) (Sid := Sid) (LA := LA) (AR := AR)) (κ : ℕ) (C : Finset (Fin 2)) :=
  (widen (LC := ControlLend P Sid) (CS := ControlSpec P Sid) (clean (A κ C))).gLiftAdversary
      (LP := LP P) (Out := OTOutput P.Output)

variable [DecidableEq Sid] [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.Offset]
  [Nonempty P.Salt] [Nonempty P.OutSalt]

/-- Retain both A's private quantum register and the fixed receiver simulator's register. -/
def simulator (sid : Sid) (encS : ProbComp P.EncCoins)
    (A : RealAdv (P := P) (Sid := Sid) (LA := LA) (AR := AR)) :
    IdealAdv (P := P) (Sid := Sid) (LA := LA) (AR := AR) where
  Reg κ := A.Reg κ ⊕ ReceiverRuntime.Reg P Sid
  machine κ C := (clean (A κ C)).comp (((ReceiverRuntime.simulator sid encS) κ C).passRight)

end QromOT.BatchOT.Global.ReceiverDummyIdeal
