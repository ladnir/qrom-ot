import QromOT.Efficiency.Honest.SeedBasis

/-! Install both explicit decoding defaults and the replacement tape samplers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.HonestQPTSeed

open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort (Inside)
open Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO (held)
open QromOT.BatchOT QromOT.BatchOTq AuthenticatedLayout ReceiverRuntime
open HonestQPTInstall HonestQPTDispatch

variable {P : Params} {Sid : Type} [Session Sid]
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt]

def rawProtocol (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (seed : P.Seed)
    (dflt : P.Table) :
    QGlobalProtocol 2 (BatchInput P) (OTOutput P.Output) (Schedule P) (Option (FS.Message P))
      (fun k => Inside (held sid 2) (SetupL P Sid k)) (Inside (held sid 2) (SetupR P))
      (fun _ => ReceiverReal.Reg P Sid) (ReceiverReal.PL P) (ReceiverReal.NL P) :=
  fun k C => {
    State := (OTReal.protocol sid encS keyS k C).State
    init := (OTReal.protocol sid encS keyS k C).init
    handle q s :=
      match q with
      | .inl j => ProbOracleComp.simulate (route sid j.1 k)
          (((OTReal.protocol sid encS keyS k C).handle (.inl j)).run s)
      | .inr j => ProbOracleComp.simulate (route sid (activeParty (.inr j)) k)
          (ProbOracleComp.simulate (ReceiverReal.interpret sid) (scheduleCode sid encS keyS k C seed dflt j s))
  }

abbrev protocol (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (seed : P.Seed) (dflt : P.Table) :=
  CertifiedRealExec.lowerProtocol (rawProtocol sid encS keyS seed dflt)

def sampled (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (seed : P.Seed) (dflt : P.Table) (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P)) :=
  fun k C => { protocol sid encS keyS seed dflt k C with
    init := (HonestQPTInit.protocol sid encS keyS send recv k C).init }

theorem activation (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (seed : P.Seed) (dflt : P.Table) (k : ℕ) (C : Finset (Fin 2)) (q : Schedule P)
    (s : (protocol sid encS keyS seed dflt k C).State) :
    (((Quantum.GlobalPort.bindTarget (protocol sid encS keyS seed dflt)) k C).handle (.inr q)).run s =
      ProbOracleComp.simulate (fun a => ProbOracleComp.simulate (CertifiedSimLower.replace BasisGates.load)
        (installedInterpret sid (activeParty (.inr q)) a)) (scheduleCode sid encS keyS k C seed dflt q s) :=
  installed_source sid (activeParty (.inr q)) k _

theorem init_encoded (D : CertifiedNetworkCodecs.Fields P) (T : HonestQPTState.TapeFields P) (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (seed : P.Seed) (d : P.Table)
    (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P)) (k : ℕ) (C : Finset (Fin 2)) :
    (CertifiedNetworkPorts.word (HonestQPTState.native P T D sid encS keyS k C)) <$>
      (sampled sid encS keyS seed d send recv k C).init =
      CertifiedNetworkPorts.word (HonestQPTState.codeAt P T D C) <$> HonestQPTInit.initAt C send recv :=
  HonestQPTInit.init_encoded D T sid encS keyS send recv k C

end QromOT.BatchOT.Global.HonestQPTSeed
