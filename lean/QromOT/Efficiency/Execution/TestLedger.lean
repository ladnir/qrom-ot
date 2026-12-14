import QromOT.Efficiency.Oracle.Gate.SenderRun
import QromOT.Efficiency.Reduction.HonestTape
import QromOT.Efficiency.Network.Widths

/-! # Separate ledgers for the two bounded-independence tests

Q counts public evaluations, W counts submitted rows and N counts local calls.
Only the private test can consume additional backend reads. No query count
serves as a time bound for its classical controller or its quantum gates.
-/

noncomputable section
namespace QromOT.BatchOT.Global.CertifiedFixed

open Cslib Turing.MultiTapeTM QromOT.BatchOTq Compact FS.Domains CertifiedHash

/-- One upper bound on the sender test's target and foreign polynomial degrees. -/
def senderK (P : Params) (Q W N : ℕ) :=
  2 * (CertifiedSender.activation P * (4 * (Q + W + N))) + 2 * (Q + W)

def honestK (P : Params) (Q W : ℕ) :=
  2 * (Q + W + PassiveReduction.reads P + 1)

theorem sender_degree (P : Params) (Q W N : ℕ) (j : Bool) :
    senderDegrees (CertifiedSender.activation P * (4 * (Q + W + N))) (Q + W) j ≤
      senderK P Q W N := by
  cases j <;> simp only [senderK,senderDegrees] <;> omega

theorem honest_degree (P : Params) (Q W κ : ℕ) (j : queryDomain) :
    mixedDegree (honestDegrees P (fun _ => Q + W) κ) (Q + W) j ≤ honestK P Q W := by
  unfold mixedDegree honestDegrees targetDegree honestK
  split
  · omega
  · rcases j with ⟨_,i|(_|(_|_))⟩ <;> simp only [passiveHat] <;> omega

variable {F : ℕ → Params} {D : ∀ k, CertifiedNetworkCodecs.Fields (F k)}
  {Q W N : ℕ → ℕ}

theorem senderK_poly (fields : CertifiedNetworkWidths.PrimitiveBounds F D)
    (q : PolynomiallyBounded Q) (w : PolynomiallyBounded W) (n : PolynomiallyBounded N) :
    PolynomiallyBounded (fun k => senderK (F k) (Q k) (W k) (N k)) := by
  have := fields.checks
  have := fields.n
  unfold senderK CertifiedSender.activation ActiveReduction.reads
  fun_prop

theorem honestK_poly (fields : CertifiedNetworkWidths.PrimitiveBounds F D)
    (q : PolynomiallyBounded Q) (w : PolynomiallyBounded W) :
    PolynomiallyBounded (fun k => honestK (F k) (Q k) (W k)) := by
  have := fields.rows
  have := fields.checks
  have := fields.n
  unfold honestK PassiveReduction.reads
  fun_prop

structure Widths (F : ℕ → Params) {Sid : Type} [Session Sid]
    {s : ℕ} (code : Sid ↪ BitString s) (C : ∀ k, Codecs (F k)) where
  input : ℕ → ℕ
  field : ℕ → ℕ
  output : ℕ → ℕ
  address : ∀ k d, domainAddressWidth code (C k) d ≤ input k
  modulus : ∀ k d, domainWidth code (C k) d ≤ field k
  result : ∀ k i, (C k i).replyWidth ≤ output k
  ipoly : PolynomiallyBounded input
  fpoly : PolynomiallyBounded field
  opoly : PolynomiallyBounded output
  frames : PolynomiallyBounded (fun k => frameWidth (F k) Sid)

variable {Sid : Type} [Session Sid] {s : ℕ} {code : Sid ↪ BitString s} {C : ∀ k, Codecs (F k)}

def Widths.bank (a : Widths F code C) (K : ℕ → ℕ) (k : ℕ) :=
  bankBound (a.input k) (a.field k) (a.output k) (K k)

theorem Widths.bank_poly (a : Widths F code C) {K : ℕ → ℕ} (h : PolynomiallyBounded K) :
    PolynomiallyBounded (a.bank K) := by
  have hi := a.ipoly
  have hf := a.fpoly
  have ho := a.opoly
  unfold bank bankBound
  fun_prop

theorem Widths.space (a : Widths F code C) (fields : CertifiedNetworkWidths.PrimitiveBounds F D)
    {K : ℕ → ℕ} (hk : PolynomiallyBounded K) (hw : PolynomiallyBounded W)
    (work : Polynomial ℕ) :
    ∃ b : Polynomial ℕ, ∀ k,
      work.eval (inputCap (encUnary k).length (a.bank K k) (Fintype.card (F k).Row)
        (frameWidth (F k) Sid) (W k)) ≤ b.eval k := by
  have h : PolynomiallyBounded (fun k => inputCap (encUnary k).length (a.bank K k)
      (Fintype.card (F k).Row) (frameWidth (F k) Sid) (W k)) := by
    have hbank := a.bank_poly hk
    have hrows := fields.rows
    have hwidth := a.frames
    simp only [inputCap,encUnary_apply,List.length_replicate]
    fun_prop
  obtain ⟨p,hp⟩ := h.exists_polynomial_le
  exact ⟨work.comp p,fun k => by rw [Polynomial.eval_comp]; exact work.eval_mono (hp k).2⟩

end QromOT.BatchOT.Global.CertifiedFixed
