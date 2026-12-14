import QromOT.Efficiency.Execution.OneReadPPT

/-! # A hosted, one-sample LWE reader -/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedPrefix
open Cslib Cslib.Crypto Cslib.Quantum Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open FullParallel Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq
open Encoding (dropDelimited dropDelimited_delimit_append)

abbrev keyLend (_ : ℕ) (_ : Sender.KeyQ) : Empty ≃ Fin 0 := Equiv.equivOfIsEmpty _ _

def payload (w : List Bool) := dropDelimited (dropDelimited w)

theorem payload_ppt : ComputableInPolyTime payload encBits encBits :=
  ComputableInPolyTime.dropDelimited.comp ComputableInPolyTime.dropDelimited

@[simp] theorem payload_pack (x t z : List Bool) : payload (pack x (pack t z)) = z := by
  simp only [payload,pack,encProd_apply,encBits_apply,dropDelimited_delimit_append]

variable {F : ℕ → Params} {J : ℕ → Type} {L R : ∀ k, J k → Type}
  {O : ℕ → Type} [∀ k, Wires (O k)]
  {iR : DepWordInterface R} {cardR : ∀ k, J k → ℕ} {lendR : ∀ k i, L k i ≃ Fin (cardR k i)}
  {Z : DepQEnvironmentOn L R} {advice : QuantumAdvice}
  {M : (k : ℕ) → Finset (Fin 0) → QMachine (O k) (fun _ : Empty => Empty)
    OracleSpec.empty (L k) (R k)}
  (port : CertifiedSender.KeyReplyPort F)

abbrev Boot (M : (k : ℕ) → Finset (Fin 0) → QMachine (O k) (fun _ : Empty => Empty)
    OracleSpec.empty (L k) (R k)) := ∀ k, List Bool → ProbComp (M k ∅).State

def hosted (Z : DepQEnvironmentOn L R) (boot : Boot M) (k : ℕ) :
    CertifiedSender.Reader (F k) :=
  reader Sender.KeyQ.challenge port (Z.linkInput M ∅ boot payload) k

theorem hosted_run (boot : Boot M) (k : ℕ) (t z : List Bool) (y : CorruptSender.Lattice.Challenge (F k)) :
    let input := pack (port.reply k .challenge y) (pack t z)
    readOnlyTest (hosted port Z boot k) k (pack t z) y =
      ({M k ∅ with init := boot k input} : QMachine _ _ _ _ _).run (Z k z) (Z.init k z) := by
  intro input
  unfold hosted
  rw [reader_run _ _ _ _ _ _ (by simp only [DepQEnvironmentOn.linkInput,payload_pack];rfl)]
  simp only [DepQEnvironmentOn.linkInput,payload_pack]
  rfl

set_option maxHeartbeats 600000 in
theorem hosted_qpt (hn : port.UniformNormalization) (hz : Z.IsQPTWithAdvice iR lendR advice)
    (cert : DepQPTCertificate M closedWords iR emptyLend lendR)
    (bound : QMachine.IsDepReplyBounded M closedWords iR emptyLend)
    (boot : Boot M)
    (hboot : IsPPTOn encEnvParam encBits (fun e =>
      (cert.codec e.secParam ∅).enc <$> boot e.secParam e.aux)) :
    (DepQEnvironmentOn.diagonal (hosted port Z boot)).IsQPTWithAdvice
      (cardS := fun _ _ => 0) port keyLend advice.interleave := by
  let _ : Subsingleton Sender.KeyQ := ⟨by rintro ⟨⟩ ⟨⟩; rfl⟩
  have hb : (Z.linkInput M ∅ boot payload).IsQPTWithAdvice closedWords emptyLend advice.interleave :=
    DepQEnvironmentOn.IsQPTWithAdvice.linkInput ∅ boot payload hz cert hboot payload_ppt bound
  exact reader_qpt (Y := fun k => CorruptSender.Lattice.Challenge (F k))
    Sender.KeyQ.challenge port keyLend hn hb

/-- The vector is read at most once, including on a caller that terminates immediately. -/
theorem hosted_single (boot : Boot M) (k : ℕ) (z : List Bool) :
    OracleComp.IsCostBounded (portCost (fun _ : Sender.KeyQ => 1))
      (hosted port Z boot k k z) 1 := one_read _ _

end QromOT.BatchOT.Global.CertifiedPrefix
