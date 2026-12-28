import QromOT.Efficiency.Sender.Insert

/-! Compile an admitted vector-key tester into a one-input decision-LWE test. -/
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
namespace QromOT.BatchOT.Global.CertifiedSender

open Cslib Cslib.Quantum Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq CorruptSender
open Turing.MultiTapeTM ComputableInPolyTime

abbrev MatrixSample (n m w : ℕ → ℕ) (k : ℕ) :=
  Matrix (Fin (m k)) (Fin (n k + 1)) (ZMod (2 ^ w k))

abbrev KeyReplyPort (F : ℕ → Params) :=
  DepWordInterface (fun k (_ : Sender.KeyQ) => Sender.KeySpec (F k) .challenge)

abbrev MatrixContext (F : ℕ → Params) (k : ℕ) :=
  (F k).Row × ((F k).Row → Row (F k))

/-- A row-major reply format and the uniform conversion of one LWE matrix to
one encoded row. The encoded context is constructed from prefix and suffix
rows, so no table or matrix sampler is needed in the word test. -/
structure MatrixReplyFormat (F : ℕ → Params) (n m w : ℕ → ℕ) (port : KeyReplyPort F) where
  rows : ℕ → ℕ
  bits : ℕ → ℕ
  rowIndex : ∀ k, (F k).Row ≃ Fin (rows k)
  word : ∀ k, Row (F k) → List Bool
  wordLength : ∀ k x, (word k x).length = bits k
  rowsBound : PolynomiallyBounded rows
  bitsBound : PolynomiallyBounded bits
  codec : ∀ k, Row (F k) ≃ MatrixSample n m w k
  encodeMatrixRow : ℕ × List Bool → List Bool
  efficientRow : ComputableInPolyTime encodeMatrixRow (encProd encUnary encBits) encBits
  matrixRow : ∀ k M, encodeMatrixRow (k, Matrix.toBinary M) = word k ((codec k).symm M)
  reply : ∀ k i x, port.reply k i x =
    (List.ofFn fun j => word k (x ((rowIndex k).symm j))).flatten

/-- If the key port uses row-major augmented-matrix words per row, the
conversion of a supplied challenge is the identity on bits. -/
def MatrixReplyFormat.matrixRows {F : ℕ → Params} {n m w : ℕ → ℕ} {port : KeyReplyPort F}
    (rows : ℕ → ℕ) (rowIndex : ∀ k, (F k).Row ≃ Fin (rows k))
    (codec : ∀ k, Row (F k) ≃ MatrixSample n m w k)
    (hrows : PolynomiallyBounded rows)
    (hn : PolynomiallyBounded n) (hm : PolynomiallyBounded m) (hw : PolynomiallyBounded w)
    (reply : ∀ k i x, port.reply k i x =
      (List.ofFn fun j => Matrix.toBinary (codec k (x ((rowIndex k).symm j)))).flatten) :
    MatrixReplyFormat F n m w port where
  rows := rows
  bits k := m k * (n k + 1) * w k
  rowIndex := rowIndex
  word k x := Matrix.toBinary (codec k x)
  wordLength k x := Matrix.length_toBinary (codec k x)
  rowsBound := hrows
  bitsBound := (hm.mul (hn.add (PolynomiallyBounded.const 1))).mul hw
  codec := codec
  encodeMatrixRow := Prod.snd
  efficientRow := snd encUnary encBits
  matrixRow k M := by rw [Equiv.apply_symm_apply]
  reply := reply

variable {F : ℕ → Params} {n m w : ℕ → ℕ} {port : KeyReplyPort F}
variable (format : MatrixReplyFormat F n m w port)

theorem MatrixReplyFormat.efficient_insert (context : ∀ k, MatrixContext F k) :
    HasPolyTimeView (fun _ => Matrix.toBinary) port
      (fun k M => matrixView (format.codec k) (context k) M) :=
  efficient_matrixView format.rowIndex format.word format.wordLength format.rowsBound
    format.bitsBound format.codec format.encodeMatrixRow format.efficientRow format.matrixRow
    port format.reply context

variable {D : ∀ k, QEnvironmentOn (fun _ (_ : Sender.KeyQ) => Empty) (Sender.KeySpec (F k))}
  {lend : ∀ _ : ℕ, Sender.KeyQ → Empty ≃ Fin 0} {a : QuantumAdvice} {z : ℕ → List Bool}

/-- Uniform QPT word simulation for every fixed row context. A single input word
carries the matrix, and the simulated vector is computed from polynomial
classical advice. The original quantum advice is passed unchanged. -/
theorem compile_matrix_test (context : ∀ k, MatrixContext F k)
    (hD : (DepQEnvironmentOn.diagonal D).IsQPTWithAdvice (cardS := fun _ _ => 0) port lend a)
    (hz : PolynomiallyBounded (fun k => (z k).length)) :
    ∃ (T : ℕ → List Bool → Game) (aux : ℕ → List Bool),
      IsQPTWithAdvice a encBool T ∧ PolynomiallyBounded (fun k => (aux k).length) ∧
      ∀ k (M : MatrixSample n m w k),
        readOnlyTest (D k) k (z k) (matrixView (format.codec k) (context k) M) =
          T k (encProd encBits encBits (aux k, Matrix.toBinary M)) :=
  (format.efficient_insert context).exists_advised_closed_test hD hz

/-- The reduced word program has polynomial device calls, request lengths and
wire use uniformly over matrices of the fixed security-parameter dimensions. -/
theorem compile_matrix_resources (context : ∀ k, MatrixContext F k)
    (hn : PolynomiallyBounded n) (hm : PolynomiallyBounded m) (hw : PolynomiallyBounded w)
    (hD : (DepQEnvironmentOn.diagonal D).IsQPTWithAdvice (cardS := fun _ _ => 0) port lend a)
    (hz : PolynomiallyBounded (fun k => (z k).length)) :
    ∃ (prog : ℕ → List Bool → FunctionOracleComp (DeviceOperation ⊕ Empty) Bool)
      (aux : ℕ → List Bool) (wireCount callCount : ℕ → ℕ),
      IsOraclePPT encBool prog ∧ PolynomiallyBounded (fun k => (aux k).length) ∧
      PolynomiallyBounded wireCount ∧ PolynomiallyBounded callCount ∧
      ∀ k (M : MatrixSample n m w k),
        let input := encProd encBits encBits (aux k, Matrix.toBinary M)
        (prog k input).IsQueryBounded (callCount k) ∧
        ((prog k input).QueriesSatisfy fun req => req.2.length ≤ callCount k) ∧
        ∃ ha : a.width k ≤ wireCount k,
          (ProbOracleComp.runWith (deviceOracle (wireCount k) Unit) (prog k input)
            (a.extend k (wireCount k) ha)).map Prod.fst =
          readOnlyTest (D k) k (z k) (matrixView (format.codec k) (context k) M) := by
  obtain ⟨T,aux,hT,haux,he⟩ := compile_matrix_test format context hD hz
  have hlen : PolynomiallyBounded (fun k => m k * (n k + 1) * w k) :=
    (hm.mul (hn.add (PolynomiallyBounded.const 1))).mul hw
  obtain ⟨prog,wireCount,callCount,hprog,hwire,hcall,h⟩ := hT.paired_resources haux hlen
  refine ⟨prog,aux,wireCount,callCount,hprog,haux,hwire,hcall,?_⟩
  intro k M
  rw [he]
  exact h k (Matrix.toBinary M) (Matrix.length_toBinary M).le

variable [∀ k, Nonempty (F k).Row] [∀ k, Nonempty (F k).RowPub] [∀ k, Nonempty (F k).Key]

/-- If the row law is ordinary decision LWE, any admitted QPT vector reader
has negligible key advantage under the one-input quantum-advice assumption. -/
theorem key_negligible_of_lwe (keyS : ∀ k, ProbComp (F k).KeyCoins)
    (noise : ∀ k, PMF (ZMod (2 ^ w k)))
    (hLaw : ∀ k, (realRow (keyS k)).map (format.codec k) = LWE.publicMatrixLaw (n k) (m k) (noise k))
    (hard : QuantumAdviceDecisionLWE n m w noise)
    (hD : (DepQEnvironmentOn.diagonal D).IsQPTWithAdvice (cardS := fun _ _ => 0) port lend a)
    (hz : PolynomiallyBounded (fun k => (z k).length)) :
    Negligible fun k => (Sender.KeyGame (F k) (keyS k)).adv (D k) k (z k) := by
  choose c hc using fun k =>
    exists_matrix_context (n k) (m k) (noise k) (keyS k) (format.codec k) (hLaw k) (D k) k (z k)
  have h := hard.readOnly hD hz (format.efficient_insert c)
  have hRows : PolynomiallyBounded (fun k => Fintype.card (F k).Row) := by
    have e (k : ℕ) : Fintype.card (F k).Row = format.rows k := by
      simpa using Fintype.card_congr (format.rowIndex k)
    simpa only [e] using format.rowsBound
  exact negligible_of_le (h.polynomiallyBounded_mul hRows) hc

end QromOT.BatchOT.Global.CertifiedSender
