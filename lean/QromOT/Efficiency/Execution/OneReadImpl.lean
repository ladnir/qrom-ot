import QromOT.Efficiency.Execution.OneReadHeader
import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Dependent

/-! # From a closed controller to a certified one-vector reduction -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedPrefix
open Cslib Cslib.Crypto Cslib.Quantum Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open FullParallel Turing.MultiTapeTM CertifiedSender

variable {H O J : ℕ → Type} {L R : ∀ k, J k → Type}
  [∀ k, Wires (O k)] {F : ℕ → Params}
  {port : KeyReplyPort F} {Z : DepQEnvironmentOn L R} {advice : QuantumAdvice}
  {iR : DepWordInterface R} {cardR : ∀ k, J k → ℕ} {lendR : ∀ k i, L k i ≃ Fin (cardR k i)}
  {T : ℕ → Type} [∀ k, Finite (T k)]

/-- The sampler may approximate only the initialization law. The public
reply bound holds for every syntactically valid reply, regardless of the
reduction state and every preceding classical and quantum query. -/
structure Code (port : KeyReplyPort F) (iR : DepWordInterface R)
    {cardR : ∀ k, J k → ℕ} (lendR : ∀ k i, L k i ≃ Fin (cardR k i))
    (G : ∀ k, H k → Closed (O k) (L k) (R k))
    (header : ∀ k, T k → CorruptSender.Lattice.Challenge (F k) → H k) where
  word : ∀ k, T k → List Bool
  size : ℕ → ℕ
  poly : PolynomiallyBounded size
  fits : ∀ k t, (word k t).length ≤ size k
  parse : ∀ k, List Bool → H k
  decode : ∀ k t z x, parse k (pack (port.reply k .challenge x) (pack (word k t) z)) = header k t x
  draw : ∀ k x, ProbComp (G k x).State
  err : ℕ → NNReal
  negl : Negligible err
  init : ∀ k t x, CloseTo (G k (header k t x)).init.eval (draw k (header k t x)).eval (err k)
  cert : DepQPTCertificate (held G draw parse) closedWords iR emptyLend lendR
  boot : IsPPTOn encEnvParam encBits (fun e =>
    (cert.codec e.secParam ∅).enc <$> load G draw parse e.secParam e.aux)

variable {G : ∀ k, H k → Closed (O k) (L k) (R k)}
    {header : ∀ k, T k → CorruptSender.Lattice.Challenge (F k) → H k}

omit [∀ k, Wires (O k)] [∀ k, Finite (T k)] in
theorem Code.bounded (c : Code port iR lendR G header)
    (b : Polynomial ℕ) (hb : ∀ k i x, (iR.reply k i x).length ≤ b.eval k) :
    QMachine.IsDepReplyBounded (held G c.draw c.parse) closedWords iR emptyLend := by
  have hs : ComputableInPolyTime (fun p : PPTParam 0 => p.secParam) (encPPTParam 0) encUnary := by
    fun_prop
  exact ⟨fun p => b.eval p.secParam,
    ((ComputableInPolyTime.unary_eval b).comp hs).polyBounded,fun p q _ _ x _ => hb p.secParam q x.1⟩

omit [∀ k, Finite (T k)] in
theorem Code.error (c : Code port iR lendR G header) (Z : DepQEnvironmentOn L R)
    (k : ℕ) (t : T k) (z : List Bool) (x : CorruptSender.Lattice.Challenge (F k)) :
    Game.advantage ((G k (header k t x)).run (Z k z) (Z.init k z))
      (readOnlyTest (hosted port Z (load G c.draw c.parse) k) k (pack (c.word k t) z) x) ≤
      c.err k := by
  rw [held_run,c.decode]
  exact withHeader_error _ _ _ (c.init k t x) _ _

/-- Convert an exact mixture into the one-input program used in the LWE
hybrid. Neither the program nor its advice depends on the tape or vector. -/
def Code.implementation (c : Code port iR lendR G header)
    (hn : port.UniformNormalization) (hz : Z.IsQPTWithAdvice iR lendR advice)
    (b : Polynomial ℕ) (hb : ∀ k i x, (iR.reply k i x).length ≤ b.eval k)
    (D : ∀ k, Reader (F k)) (z : ℕ → List Bool)
    (hzlen : PolynomiallyBounded fun k => (z k).length)
    (tape : ∀ k, PMF (T k))
    (mixture : ∀ k x, readOnlyTest (D k) k (z k) x =
      (tape k).bind fun t => (G k (header k t x)).run (Z k (z k)) (Z.init k (z k))) :
    Implementation port D z where
  Tape := T
  tape := tape
  aux k t := pack (c.word k t) (z k)
  bound k := 2 * c.size k + 1 + (z k).length
  poly := (((PolynomiallyBounded.const 2).mul c.poly).add (.const 1)).add hzlen
  fits k t := by
    simp only [pack,length_encProd,encBits_apply]
    have := c.fits k t
    omega
  program := hosted port Z (load G c.draw c.parse)
  lend := keyLend
  advice := advice.interleave
  efficient := hosted_qpt port hn hz c.cert (c.bounded b hb) _ c.boot
  error := c.err
  negligible := c.negl
  correct k x := by
    rw [mixture]
    exact Game.advantage_bind_le_nnreal _ _ _ fun t => c.error Z k t _ x

end QromOT.BatchOT.Global.CertifiedPrefix
