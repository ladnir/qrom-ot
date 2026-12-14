import EchoOT.BatchOT.Global.M6HonestQPTFallback

/-! The real endpoint with explicit decoding defaults and replaceable tapes. -/

noncomputable section
namespace EchoOT.BatchOT.Global.M6HonestQPTFallbackInit

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq M6HonestQPTState

variable {P : Params} {Sid : Type} [Session Sid] [Nonempty P.Table] [Nonempty P.Seed]
  [Nonempty P.OutSeed] [Nonempty {Δ : P.L // P.π Δ = 1}] [Nonempty P.Salt]
  [Nonempty P.Offset] [Nonempty P.OutSalt]

/-- Explicit fallback decoding and tape resampling leave the state type fixed.
Every activation uses the native, explicitly defaulted lowerer. -/
def protocol (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table)
    (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P)) :=
  fun k C =>
    { M6HonestQPTFallback.protocol sid encS keyS d k C with
      init := (M6HonestQPTInit.protocol sid encS keyS send recv k C).init }

theorem protocol_handle (sid : Sid) (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (d : P.Table) (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P))
    (k : ℕ) (C : Finset (Fin 2)) :
    (protocol sid encS keyS d send recv k C).handle =
      (M6HonestQPTFallback.protocol sid encS keyS d k C).handle := rfl

theorem init_encoded (D : M6NetworkCodecs.Fields P) (T : TapeFields P) (sid : Sid)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins) (d : P.Table)
    (send : ProbComp (SendCoins P)) (recv : ProbComp (RecvCoins P)) (k : ℕ) (C : Finset (Fin 2)) :
    (M6NetworkPorts.word (native P T D sid encS keyS k C)) <$> (protocol sid encS keyS d send recv k C).init =
      M6NetworkPorts.word (codeAt P T D C) <$> M6HonestQPTInit.initAt C send recv :=
  M6HonestQPTInit.init_encoded D T sid encS keyS send recv k C

end EchoOT.BatchOT.Global.M6HonestQPTFallbackInit
