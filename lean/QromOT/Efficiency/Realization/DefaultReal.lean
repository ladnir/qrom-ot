import QromOT.Efficiency.Realization.DefaultTapes
import QromOT.Efficiency.Reduction.Codec.SenderDefault

/-! Canonical real tape defaults from individual encoded fields. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.CertifiedStrictDefault

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Receiver.Rows CertifiedNetworkCodecs CertifiedNetworkPorts
open HonestQPTState (TapeFields rows sendCoins recvCoins)
open CertifiedFixedCodec HonestQPTFamily CertifiedProfile PassiveQPTInit
open CertifiedSender (KeyReplyPort)
open Turing.MultiTapeTM ComputableInPolyTime

variable {Sid : Type} [Session Sid] [DecidableEq Sid] {F : ℕ → Params}
  [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Seed] [∀ k, Nonempty (F k).OutSeed]
  [∀ k, Nonempty {Δ : (F k).L // (F k).π Δ = 1}] [∀ k, Nonempty (F k).Salt]
  [∀ k, Nonempty (F k).Offset] [∀ k, Nonempty (F k).OutSalt]
  [∀ k, Nonempty (F k).Row] [∀ k, Nonempty (F k).RowPub]
  (I : Instances F) (D : ∀ k, Fields (F k)) (sid : Sid)
  {s : ℕ} {sidCode : Sid ↪ BitString s} {coords : ∀ k, QromOT.BatchOT.CertifiedHash.Codecs (F k)}
  {port : KeyReplyPort F} (r : ReductionFields I D sid port sidCode coords)

structure ScalarDefaults where
  label : DefaultWord (fun k => (F k).labCode)
  odd : DefaultWord (fun k => (r.tapes k).odd)
  salt : DefaultWord (fun k => (F k).saltCode)
  offset : DefaultWord (fun k => (F k).offsetCode)
  encryption : DefaultWord (fun k => (r.tapes k).encryption)
  outSalt : DefaultWord (fun k => (F k).outSaltCode)
  tail : DefaultWord r.tail
  message : DefaultWord (fun k => (D k).message)

variable (d : ScalarDefaults I D sid r)

def sendDefault : DefaultWord (fun k => sendCoins (F k) (r.tapes k)) :=
  ((d.label.row (F := F) r.sizes.rows).prod (d.odd.prod (d.salt.prod (d.offset.prod
    (d.offset.prod ((d.encryption.row (F := F) r.sizes.rows).prod d.outSalt)))))).transfer _

def recvDefault : DefaultWord (fun k => recvCoins (F k) (r.tapes k) (D k)) :=
  let bit := (DefaultWord.ofConst zmod2Code 0).row (F := F) r.sizes.rows
  let key := r.keygen.row (F := F) r.sizes.rows
  let pad := r.pad.row (F := F) r.sizes.rows
  (bit.prod (key.prod (pad.prod (pad.prod (r.seed.prod r.outSeed))))).transfer _

def realData : Data F where
  enc := I.enc
  key := I.key
  seed := r.seed.val
  table := r.read.fallback
  sendDraw := (sendCoinsDraw r.sizes r.passive).draw
  recvDraw := (recvCoinsDraw r.sizes r.passive).draw
  defaultSend := (sendDefault I D sid r d).val
  defaultRecv := (recvDefault I D sid r).val

def realTapes (a : ScalarAccuracy r.passive) : Tapes I (realData I D sid r d) where
  enc := rfl
  key := rfl
  εS := PassiveQPTInit.simError r.passive a
  εR := PassiveQPTInit.simError r.passive a
  smallS := simError_negligible r.passive r.sizes a
  smallR := simError_negligible r.passive r.sizes a
  send k := ((sendCoinsDraw r.sizes r.passive).close k).mono (sendError r.sizes r.passive a k)
  recv k := ((recvCoinsDraw r.sizes r.passive).close k).mono (recvError r.sizes r.passive a k)

omit [∀ k, Nonempty (F k).Table] [∀ k, Nonempty (F k).Row] [∀ k, Nonempty (F k).RowPub] in theorem realWords : CertifiedStrictInitFamily.RealTapeWords I D sid r (realData I D sid r d) where
  seed := r.seed.ppt
  defaultSend := (sendDefault I D sid r d).ppt
  defaultRecv := (recvDefault I D sid r).ppt
  sendDraw := (sendCoinsDraw r.sizes r.passive).ppt.preprocess (by fun_prop)
  recvDraw := (recvCoinsDraw r.sizes r.passive).ppt.preprocess (by fun_prop)
  table := rfl

end QromOT.BatchOT.Global.CertifiedStrictDefault
