import QromOT.Efficiency.Execution.OneReadImpl
import QromOT.Efficiency.Sampling.Parser
import QromOT.Efficiency.Sampling.Tables

/-! # Uniform controller for a raw coefficient bank and one challenge

The controller is independent of the distribution of the coefficients and of
the caller's budgets. Parsing a malformed word is total. Only the length and
the law of the distribution on valid inputs enter the reduction.
-/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed
open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.Quantum FullParallel Turing.MultiTapeTM CertifiedPrefix CertifiedHash
open Cslib.Encoding (undelimit undelimit_delimit_append)

variable {F : ℕ → Params} {O J : ℕ → Type} {L R : ∀ k, J k → Type}
    {cardR : ∀ k, J k → ℕ} {port : CertifiedSender.KeyReplyPort F}
    {iR : DepWordInterface R} {lendR : ∀ k i, L k i ≃ Fin (cardR k i)}
    {G : ∀ k, Header (F k) → Closed (O k) (L k) (R k)}

def parseHeader (port : CertifiedSender.KeyReplyPort F) (k : ℕ) (w : List Bool) : Header (F k) :=
  (bankInput w, port.decodeReply k .challenge (undelimit w))

theorem parseHeader_eq (k : ℕ) (x : CorruptSender.Lattice.Challenge (F k))
    (ds : List QueryData) (z : List Bool) :
    parseHeader port k (pack (port.reply k .challenge x) (pack (encList queryEncoding ds) z)) =
      (ds, x) := by
  unfold parseHeader
  rw [bankInput_eq]
  simp only [pack,encProd_apply,encBits_apply,undelimit_delimit_append,port.decodeReply_reply]

structure Controller (port : CertifiedSender.KeyReplyPort F) (iR : DepWordInterface R)
    {cardR : ∀ k, J k → ℕ} (lendR : ∀ k i, L k i ≃ Fin (cardR k i))
    (G : ∀ k, Header (F k) → Closed (O k) (L k) (R k)) where
  draw : ∀ k x, ProbComp (G k x).State
  err : ℕ → NNReal
  negl : Negligible err
  init : ∀ k x, CloseTo (G k x).init.eval (draw k x).eval (err k)
  cert : DepQPTCertificate (held G draw (parseHeader port)) closedWords iR emptyLend lendR
  boot : IsPPTOn encEnvParam encBits (fun e =>
    (cert.codec e.secParam ∅).enc <$> load G draw (parseHeader port) e.secParam e.aux)

def Controller.code (c : Controller port iR lendR G) {T : ℕ → Type}
    (ds : ∀ k, T k → List QueryData) (size : ℕ → ℕ) (poly : PolynomiallyBounded size)
    (fits : ∀ k t, (encList queryEncoding (ds k t)).length ≤ size k) :
    Code port iR lendR G (fun k t x => (ds k t,x)) where
  word k t := encList queryEncoding (ds k t)
  size := size
  poly := poly
  fits := fits
  parse := parseHeader port
  decode _ _ _ _ := parseHeader_eq _ _ _ _
  draw := c.draw
  err := c.err
  negl := c.negl
  init _ _ _ := c.init _ _
  cert := c.cert
  boot := c.boot

end QromOT.BatchOT.Global.CertifiedFixed
