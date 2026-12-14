import QromOT.Efficiency.Honest.Fallback

/-! The real endpoint with explicit decoding defaults and replaceable tapes. -/

noncomputable section
namespace QromOT.BatchOT.Global.HonestQPTFallbackInit

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq HonestQPTState

variable {P : Params} {Sid : Type} [Session Sid] [Nonempty P.Table] [Nonempty P.Seed]
  [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Explicit fallback decoding and tape resampling leave the state type fixed.
Every activation uses the native, explicitly defaulted lowerer. -/
def protocol (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table)
    (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P)) :=
  fun k C =>
    { HonestQPTFallback.protocol sid encS keyS d k C with
      init := (HonestQPTInit.protocol sid encS keyS send recv k C).init }

theorem protocol_handle (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (d : P.Table) (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P))
    (k : ℕ) (C : Finset (Fin 2)) :
    (protocol sid encS keyS d send recv k C).handle =
      (HonestQPTFallback.protocol sid encS keyS d k C).handle := rfl

theorem init_encoded (D : CertifiedNetworkCodecs.Fields P) (T : TapeFields P) (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table)
    (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P)) (k : ℕ) (C : Finset (Fin 2)) :
    (CertifiedNetworkPorts.word (native P T D sid encS keyS k C)) <$> (protocol sid encS keyS d send recv k C).init =
      CertifiedNetworkPorts.word (codeAt P T D C) <$> HonestQPTInit.initAt C send recv :=
  HonestQPTInit.init_encoded D T sid encS keyS send recv k C

end QromOT.BatchOT.Global.HonestQPTFallbackInit
