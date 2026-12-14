import EchoOT.BatchOT.Global.M7Field
import EchoOT.BatchOT.Global.M6FixedCodecSenderDefault
import EchoOT.Compressed.AsymBinary38Words

/-! Canonical typed defaults for the growing binary field encodings. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace EchoOT.BatchOT.Global.M7SampleDefaults

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open EchoOT.BatchOT EchoOT.BatchOTq FS.Growing38
open M6FixedCodec M6NetworkPorts M6HonestQPTState
open Turing.MultiTapeTM ComputableInPolyTime

def bits {d : ℕ → ℕ} (h : ComputableInPolyTime d encUnary encUnary) :
    DefaultWord (fun k => bitsCode (d k)) where
  val _ := 0
  ppt := ((bitsReplicate false).comp h).of_enc_eq fun k =>
    congrArg encBits (FS.Asym.Narrow.Binary38.code_zero (d k))

variable (R : Row)

def key : DefaultWord (fun k => (params R k).keyCode) := bits keySize_ppt
def pad : DefaultWord (fun k => (params R k).padCode) := bits n_ppt
def seed : DefaultWord (fun k => (params R k).seedCode) := bits digest_ppt
def outSeed : DefaultWord (fun k => (M7Field.D R k).outSeed) := (bits id').vector n_ppt
def keygen : DefaultWord (fun k => (M7Field.T R k).keygen) := bits kcSize_ppt
def labelDefault : DefaultWord (fun k => (params R k).labCode) := bits label_ppt
def odd : DefaultWord (fun k => (M7Field.T R k).odd) := (bits tail_ppt).transfer (M7Field.oddEquiv R)
def salt : DefaultWord (fun k => (params R k).saltCode) := bits (unary_mul' (const 2) id')
def offset : DefaultWord (fun k => (params R k).offsetCode) := bits (const 0)
def encryption : DefaultWord (fun k => (M7Field.T R k).encryption) := bits ecSize_ppt
def outSalt : DefaultWord (fun k => (params R k).outSaltCode) := bits n_ppt
def message : DefaultWord (fun k => (M7Field.D R k).message) := bits n_ppt

def cold {H : ∀ k, Receiver.Rows.RowHiding (params R k)} {tail : ∀ k, BitCode (H k).Tail}
    (tailDefault : DefaultWord tail) :
    DefaultWord (fun k => honestCoins (params R k) (M7Field.T R k) (M7Field.D R k) (tail k)) := by
  let w := M7Field.fieldWidths R
  let b := DefaultWord.ofConst zmod2Code 0
  let n := ((key R).prod ((pad R).both.prod (pad R).both)).row w.rows
  let kc := (keygen R).row w.rows
  let K := (key R).both.row w.rows
  let enc := ((encryption R).row w.rows).prod (outSalt R)
  let offsets := (offset R).prod ((offset R).prod enc)
  let aux := (odd R).prod ((salt R).prod offsets)
  let sc : DefaultWord (fun k => sendCoins (params R k) (M7Field.T R k)) :=
    (((labelDefault R).row w.rows).prod aux).transfer _
  let tl := tailDefault.both.row w.rows
  let W := (b.both.vector w.checks).transfer
    (fun k => Equiv.arrowCongr (M7Field.D R k).checks (Equiv.refl _))
  let U := ((message R).vector (const 2)).vector w.n
  let suffix := sc.prod (tl.prod ((b.vector w.n).prod (W.prod U)))
  let body := (b.row w.rows).prod (kc.prod (K.prod ((seed R).prod ((outSeed R).prod suffix))))
  exact (n.prod body).transfer _

end EchoOT.BatchOT.Global.M7SampleDefaults
