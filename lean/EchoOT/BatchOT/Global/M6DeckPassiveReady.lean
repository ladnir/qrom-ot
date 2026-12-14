import EchoOT.BatchOT.Global.M6DeckPassiveGlobal
import EchoOT.BatchOT.Global.M6DeckPassiveBody
import EchoOT.BatchOT.Global.M6DeckSenderDispatch

/-! # Preparing the actual passive test controller for a coherent query -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace EchoOT.BatchOT.Global.M6Profile

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Cslib.Crypto.Protocols.UC.Quantum.Computational
open EchoOT.BatchOTq AuthenticatedLayout M6NetworkPorts M6NetworkBounds
open EchoOT.BatchOT.M6Hash
open M6Sender (KeyReplyPort Implementation)
open Turing.MultiTapeTM

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}]
  [∀ k, Nonempty (F k).Salt] [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]

variable (I : Instances F) (D : ∀ k, M6NetworkCodecs.Fields (F k))
    (sid : Sid)

open M6Fixed FS AuthReceiverReplay M6PartyUniform
open EchoOT.BatchOTq.Compact.PassiveReduction
open AuthenticatedAbsorb (direct)
open AuthReceiverReplayCaller (writeCost)
open Cslib.Probability.PMF (uniformOfFintype)
variable {coords : ∀ k, Codecs (F k)} {s : ℕ} {sidCode : Sid ↪ BitString s}
  {port : KeyReplyPort F}
  {circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s) (fun _ => sidCode) coords (fun _ => sid)}

variable (c : ∀ k, BitCode (HonestPublicState (I.hide k)))
    (d : ∀ k, HonestPublicState (I.hide k))

open ComputableInPolyTime M6Prefix
open Cslib.Encoding (undelimit dropDelimited)
open Cslib.Probability FullParallel M6Gate M6SetupWords
variable {X : Type} {enc : X ↪ List Bool} {k : X → ℕ} {st msg : X → List Bool}

def passiveLocal (k : ℕ) (w : List Bool) :=
  readWord (c k) (d k) (undelimit (payload w))

def passiveTables (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k))
    (k : ℕ) (w : List Bool) :=
  unpack (M6Hash.lookup (S := fun _ => Sid) (s := fun _ => s)
    (fun _ => sidCode) coords (fun _ => sid) k (bankInput w))

def passiveDraw (port : KeyReplyPort F)
    (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k))
    (k : ℕ) (w : List Bool) :=
  let y := passiveLocal I c d k w
  let t := passiveTables sid sidCode coords k w sid
  (prepareHonest (I.hide k) t (parseHeader port k w).2 y.2).run y.1

abbrev Prepared := List Bool × DoubleParameters ℕ
def prepEnc := encProd encBits (doubleEncoding encUnary)

def passiveReady (port : KeyReplyPort F)
    (sidCode : Sid ↪ BitString s) (coords : ∀ k, Codecs (F k))
    (k : ℕ) (w : List Bool) : ProbComp Prepared :=
  let t := passiveTables sid sidCode coords k w sid
  let ch := (parseHeader port k w).2
  (fun z =>
    let data := (readyValue (I.hide k) t.main t.bind ch z.2).1
    (word (c k) (z.2,some z.1), honestInput (S := fun _ => Sid) (b := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid) k (bankInput w) data z.1 (history (F k) Sid w)))
      <$> passiveDraw I sid c d port sidCode coords k w

def issuePrepared
    (circuit : DoubleCircuit encUnary (Sid := fun _ => Sid) (s := fun _ => s)
      (fun _ => sidCode) coords (fun _ => sid))
    (p : Polynomial ℕ) (r : PPTParam 0) (w : List Bool) (z : Prepared) :=
  (fun _ => (([] : List Bool),Encoding.delimit z.1 ++
    (cacheCode (A (F r.secParam) Sid) (B (F r.secParam))).enc (history (F r.secParam) Sid w))) <$>
    qLowerWith WordInterface.empty (emptyLend 0)
      (WirePos.frame (Fin.valEmbedding : Fin (p.eval r.secParam) ↪ ℕ)
        (doubleInput F (fun _ => Sid) z.2 + doubleOutput F z.2) (Equiv.refl _))
      r.replyBound ((compile circuit z.2).issue (p.eval r.secParam))

end EchoOT.BatchOT.Global.M6Profile
