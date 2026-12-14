import EchoOT.BatchOT.Global.M6FixedCodecTickStep
import EchoOT.BatchOT.Global.M6FixedCodecSenderNetwork

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EchoOT.BatchOT.Global.M6Profile
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open EchoOT.BatchOTq AuthenticatedLayout AuthReceiverReplay M6NetworkPorts M6NetworkBounds
open EchoOT.BatchOT.M6Hash Cslib.Probability FullParallel
open M6Sender (KeyReplyPort)
open Turing.MultiTapeTM ComputableInPolyTime
open M6Fixed FS M6Gate M6Rows M6Prefix M6SetupWords M6FixedCodec M6HonestQPTFrame M6PartyUniform
open M6HonestQPTField (Algebra Crypto)
open M6HonestQPTTags (CheckIndex)
open M6HonestQPTFirst (LocalWidths)
open M6NetworkCodecs (Fields)

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
variable (I : Instances F) (D : ∀ k, Fields (F k))
    (T : ∀ k, M6HonestQPTState.TapeFields (F k)) (sid : Sid)
    (d : ∀ k, KeyMemory.Coins (F k) × KeyMemory.Memory (F k))
variable {coords : ∀ k, Codecs (F k)} {s : ℕ} {sidCode : Sid ↪ BitString s}

theorem senderStep_network_fixed (u : PublicWords sidCode coords sid)
    (port : KeyReplyPort F)
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (w : FieldWidths F D T) (v : FieldValidity F D T)
    (alg : Algebra F D) (crypto : Crypto F D T) (idx : CheckIndex F D) (wa : LocalWidths F)
    (nw : ComputableInPolyTime (fun k => (F k).w) encUnary encUnary)
    (hd : ComputableInPolyTime (fun k => word (senderCode D T k) (d k)) encUnary encBits)
    (eval : (ℕ × Word) → Word → Word)
    (he : ComputableInPolyTime (Function.uncurry eval) (encProd (encProd encUnary encBits) encBits) encBits)
    (exactEval : ∀ k raw (a : Key (F k)),
      let c := (senderLocal (senderCode D T) d k raw).1
      let tab := deckTables (code := fun _ => sidCode) (C := coords) (sid := fun _ => sid)
        k (parseHeader port k raw) c
      eval (k,raw) (List.ofFn (encodeAddress sid a)) =
        List.ofFn (encodeAnswer (Sid := Sid) a (readTables tab (sid,a)))) :
    IsOraclePPTOn testEnc (encProd encBits encBits)
      (senderStep I D sid (senderCode D T) d port circuit p (.inl (.inr ()))) := by
  let tick := fun k raw start st => senderTickStep sid eval (k,raw) alg crypto idx k start st
  refine senderStep_network I D T sid d u port circuit p w v hd tick ?_ ?_
  · let base := encProd encBool encBits
    let tail := encProd encBits base
    let restart := (snd encUnary tail)
    let k := fst encUnary tail
    let raw := (fst encBits base).comp restart
    let rest := (snd encBits base).comp restart
    exact senderTickStep_lift sid he alg crypto idx w wa (uniform_senderCoins w v).width
      u.addr nw (k.prod raw) k ((fst encBool encBits).comp rest) ((snd encBool encBits).comp rest)
  · intro k raw start m
    let c := (senderLocal (senderCode D T) d k raw).1
    exact senderTickStep_exact sid eval (k,raw) alg crypto idx k _ (exactEval k raw) c m start

end EchoOT.BatchOT.Global.M6Profile
