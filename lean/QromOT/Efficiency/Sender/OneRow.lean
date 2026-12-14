import QromOT.Efficiency.Sender.SeededGlobal
import CslibFrontier.Crypto.Computational.ProductHybrid
import CslibFrontier.Crypto.Computational.QuantumSample
import CslibFrontier.Crypto.Computational.LWE.Basic

/-! The seeded sender test reduces to a single row with a fixed context. -/
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
namespace QromOT.BatchOT.Global.CertifiedSender

open Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOT QromOT.BatchOTq Compact CorruptSender
open Cslib.Probability.PMF (uniformOfFintype pi pi_bind pi_map pi_uniformOfFintype
  uniformOfFintype_bind_map uniformOfFintype_map_equiv)

variable {P : Params} [Nonempty P.RowPub]

abbrev Row (P : Params) := P.RowPub × P.Key

def realRow (keyS : ProbComp P.KeyCoins) : PMF (Row P) :=
  (uniformOfFintype P.RowPub).bind fun A => keyS.eval.map fun c => (A, P.pubKey A c)

def uniformRow [Nonempty P.Key] : PMF (Row P) := uniformOfFintype _

theorem keyReal_rows (keyS : ProbComp P.KeyCoins) :
    (Sender.keyReal P keyS).eval = pi (fun _ : P.Row => realRow keyS) := by
  simp only [Sender.keyReal, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  unfold realRow
  rw [pi_bind, pi_uniformOfFintype]
  congr 1
  funext A
  rw [pi_map, BatchOTq.Final.samplePi_eval_pi]
  exact PMF.bind_pure_comp _ _

theorem keyUniform_rows [Nonempty P.Key] :
    (Sender.keyUniform P).eval = pi (fun _ : P.Row => uniformRow (P := P)) := by
  simp only [Sender.keyUniform, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, uniformRow]
  rw [pi_uniformOfFintype]
  have h : ((uniformOfFintype (P.Row → P.RowPub)).bind fun A =>
      (uniformOfFintype (P.Row → P.Key)).map fun K => fun i => (A i, K i)) =
      uniformOfFintype (P.Row → Row P) := by
    rw [uniformOfFintype_bind_map]
    exact uniformOfFintype_map_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm
  exact Eq.trans (congrArg _ (funext fun A => PMF.bind_pure_comp _ _)) h

omit [Nonempty P.RowPub] in
/-- A vector key-world test has the one-sample game representation. -/
theorem key_readOnly (law : ProbComp (Lattice.Challenge P))
    (D : QEnvironmentOn (fun _ (_ : Sender.KeyQ) => Empty) (Sender.KeySpec P))
    (k : ℕ) (z : List Bool) :
    (Sender.keyWorld P law k).run (D k z) (D.init k z) =
      law.eval.bind (readOnlyTest D k z) := by
  rw [QMachine.run_eq_bind]
  exact congrArg _ (funext fun K => (QMachine.run_of_init_pure
    (readOnlyInput (ι := Sender.KeyQ) K) (D k z) (D.init k z) K rfl).symm)

variable [Nonempty P.Row] [Nonempty P.Key]

/-- Fixing all adjacent-hybrid context rows loses at most the number of
rows. The test's advice and program are the same for either challenge law. -/
theorem exists_row_context (keyS : ProbComp P.KeyCoins)
    (D : QEnvironmentOn (fun _ (_ : Sender.KeyQ) => Empty) (Sender.KeySpec P))
    (k : ℕ) (z : List Bool) :
    ∃ c : P.Row × (P.Row → Row P),
      (Sender.KeyGame P keyS).adv D k z ≤ Fintype.card P.Row *
        Game.advantage ((realRow keyS).bind fun x => readOnlyTest D k z (Function.update c.2 c.1 x))
          (uniformRow.bind fun x => readOnlyTest D k z (Function.update c.2 c.1 x)) := by
  let e := Fintype.equivFin P.Row
  let lift : (Fin (Fintype.card P.Row) → Row P) → (P.Row → Row P) := fun r i => r (e i)
  let test := readOnlyTest D k z ∘ lift
  let : NeZero (Fintype.card P.Row) := ⟨Fintype.card_ne_zero⟩
  obtain ⟨⟨i, r⟩,hr⟩ := Game.exists_fixed_context (realRow keyS) uniformRow test
  refine ⟨⟨e.symm i,lift r⟩,?_⟩
  have out (x : Row P) : Function.update (lift r) (e.symm i) x = lift (Function.update r i x) := by
    funext j
    by_cases he : e j = i
    · have hj : j = e.symm i := (Equiv.eq_symm_apply e).mpr he
      simp [hj, lift]
    · have hj : j ≠ e.symm i := fun h => he (by simp [h])
      simp [he, hj, lift]
  simp only [QGame.adv, QWorld.dist, Sender.KeyGame, key_readOnly, keyReal_rows, keyUniform_rows]
  simp only [out]
  have hp (p : PMF (Row P)) :
      ((pi (fun _ : Fin (Fintype.card P.Row) => p)).bind test) =
      (pi (fun _ : P.Row => p)).bind (readOnlyTest D k z) := by
    unfold test
    rw [← PMF.bind_map]
    congr 1
    let el : (Fin (Fintype.card P.Row) → Row P) ≃ (P.Row → Row P) :=
      Equiv.arrowCongr e.symm (Equiv.refl _)
    change (pi (fun _ : Fin (Fintype.card P.Row) => p)).map el = _
    ext x
    rw [Probability.PMF.map_equiv_apply, Probability.PMF.pi_apply, Probability.PMF.pi_apply]
    exact Fintype.prod_equiv e.symm _ _ (fun i => rfl)
  rw [← hp, ← hp]
  exact hr

/-- Insert the independent augmented LWE matrix into the selected row. The
other rows are fixed and do not depend on this draw. -/
def matrixView {R : Type} {n m : ℕ}
    (codec : Row P ≃ Matrix (Fin m) (Fin (n+1)) R)
    (c : P.Row × (P.Row → Row P)) (x : Matrix (Fin m) (Fin (n+1)) R) :
    Lattice.Challenge P := Function.update c.2 c.1 (codec.symm x)

/-- Ordinary single-matrix LWE bound for any row law realized by an exact codec.
The remaining growing-family obligations are the row law and efficient reply encoding. -/
theorem exists_matrix_context {R : Type} [CommRing R] [Fintype R] [Nonempty R]
    (n m : ℕ) (noise : PMF R) (keyS : ProbComp P.KeyCoins)
    (codec : Row P ≃ Matrix (Fin m) (Fin (n+1)) R)
    (hLaw : (realRow keyS).map codec = LWE.publicMatrixLaw n m noise)
    (D : QEnvironmentOn (fun _ (_ : Sender.KeyQ) => Empty) (Sender.KeySpec P))
    (k : ℕ) (z : List Bool) :
    ∃ c : P.Row × (P.Row → Row P),
      (Sender.KeyGame P keyS).adv D k z ≤ Fintype.card P.Row *
        Game.advantage ((LWE.publicMatrixLaw n m noise).bind fun x => readOnlyTest D k z (matrixView codec c x))
          ((uniformOfFintype _).bind fun x => readOnlyTest D k z (matrixView codec c x)) := by
  obtain ⟨c,hc⟩ := exists_row_context keyS D k z
  refine ⟨c,?_⟩
  have hu : uniformOfFintype (Matrix (Fin m) (Fin (n+1)) R) =
      (uniformRow (P := P)).map codec := (uniformOfFintype_map_equiv codec).symm
  rw [← hLaw, hu, PMF.bind_map, PMF.bind_map]
  simpa only [Function.comp_def, matrixView, Equiv.symm_apply_apply] using hc

open AuthReceiverReplayCaller (ScopedCaller environment)
open OracleComp (IsCostBounded)

variable {Sid AQ AR : Type} [Session Sid] [DecidableEq Sid] {LA : ℕ → AQ → Type}
  [Nonempty P.Table] [Nonempty P.Seed] [Nonempty P.OutSeed]
  [Nonempty P.Salt] [Nonempty P.Offset] [Nonempty P.OutSalt] [Nonempty {Δ : P.L // P.π Δ = 1}]

/-- The exact global sender comparison with one ordinary LWE challenge and
one fixed row context. Both oracle banks in the named test use seed samplers. -/
theorem per_context_matrix {R : Type} [CommRing R] [Fintype R] [Nonempty R]
    (s : Sid) (n m : ℕ) (noise : PMF R)
    (encS : ProbComp P.EncCoins) (keyS : ProbComp P.KeyCoins)
    (codec : Row P ≃ Matrix (Fin m) (Fin (n+1)) R)
    (hLaw : (realRow keyS).map codec = LWE.publicMatrixLaw n m noise)
    (cfg : SimConfig P) (H : Receiver.Rows.RowHiding P) {p : ℝ}
    (h : OTSecurity.Assumptions encS keyS cfg H p)
    (hash : FS.Seeded.Hashes P) (foreign : ForeignSeed.Hashes P Sid)
    (hout : ∀ d, Nonempty (P.Out d))
    (A : AuthenticatedReceiver.RealAdv P s AQ AR LA) (Z : ScopedCaller P s {0} AQ AR LA)
    (k : ℕ) (z : List Bool) {Q Qw N : ℕ}
    (hQ : IsCostBounded (portCost AuthReceiverReplay.inputCost) (AuthenticatedAbsorb.joint A {0} Z k z) (Q+Qw))
    (hN : IsCostBounded (portCost localCalls) (AuthenticatedAbsorb.joint A {0} Z k z) N) :
    let D := seededTest s keyS hash foreign (activation P * (4 * (Q + Qw + N))) (Q + Qw) A Z
    ∃ c : P.Row × (P.Row → Row P),
      |((Quantum.GlobalPort.exec (AuthenticatedLayout.nativeSetup P Sid)
        (AuthenticatedReal.protocol s encS keyS) A {0} Z k z) true).toReal -
      ((Quantum.GlobalPort.exec (AuthenticatedLayout.nativeSetup P Sid) (AuthenticatedForward.protocol s)
        (AuthSender.simulator s keyS cfg A) {0} Z k z) true).toReal| ≤
      (Fintype.card P.Row : ℝ) *
        (Game.advantage ((LWE.publicMatrixLaw n m noise).bind fun x => readOnlyTest D k z (matrixView codec c x))
          ((uniformOfFintype _).bind fun x => readOnlyTest D k z (matrixView codec c x)) : ℝ) +
        OTSecurity.senderLoss (Q + Qw) p + OTSecurity.firstLoss P (Q + Qw) := by
  intro D
  obtain ⟨c,hc⟩ := exists_matrix_context n m noise keyS codec hLaw D k z
  refine ⟨c,?_⟩
  have he := AuthSender.per_context s encS keyS cfg H h A Z k z (Q+Qw)
    (AuthReceiverReplayCaller.compile_cost s {0} A Z k z hQ)
  have hd : (Sender.KeyGame P keyS).adv D k z =
      (Sender.KeyGame P keyS).adv (AuthSender.keyTest s encS keyS A Z) k z :=
    seededTest_adv s h.sound.pad_two encS keyS hash foreign hout A Z k z hQ hN
  rw [← hd] at he
  refine he.trans ?_
  gcongr
  exact_mod_cast hc

end QromOT.BatchOT.Global.CertifiedSender
