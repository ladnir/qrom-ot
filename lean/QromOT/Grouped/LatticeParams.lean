import QromOT.Grouped.Shape
import QromOT.Regev.Correct
import QromOT.Regev.Hiding

/-! # A growing four-way instance of the Gaussian Regev row cipher

Each group carries two raw choice bits. There are k+1 groups, k+1 output
choices and k+1 surplus bits. The row algorithm and its tapes are unchanged.
-/
noncomputable section
namespace QromOT.BatchOT.Grouped.Lattice
open Cslib Cslib.Crypto QromOT.BatchOTq
open Cslib.Crypto.Protocols.UC.Quantum
open FS.Growing FS.Growing.Regev
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 1100

def rawRows (k : ℕ) := n k + n k
def count (k : ℕ) := 6 * (k + 5 + 2 * rawRows k)
def patterns (k : ℕ) := 2*k + label k * 2 * 4 * n k
def digestSize (k : ℕ) := k + (k + patterns k + 4)
def answerSize (k : ℕ) := aSize k + keySize k + n k * 2 + count k *
  Check.size (rawRows k) (count k) + tail k + 1
def split (k : ℕ) : Fin (rawRows k) ≃ Fin (n k) ⊕ Fin (n k) := finSumFinEquiv.symm

def batch (k : ℕ) : Params where
  Row := Fin (rawRows k)
  n := n k
  Check := Fin (count k)
  L := Bits (label k)
  π := proj k
  M := Bits (n k)
  RowPub := Bits (aSize k)
  SharedPub := Bits 0
  Key := Bits (keySize k)
  Pad := Bits (n k * 2)
  Secret := Bits (kcSize k)
  KeyCoins := Bits (kcSize k)
  keyLaw := Probability.PMF.uniformOfFintype _
  secret := id
  pubKey := scheme.pub k
  RowCt := CT k
  Offset := Bits 0
  EncCoins := Bits (ecSize k)
  encLaw := Probability.PMF.uniformOfFintype _
  encrypt A _ K l _ e := (scheme.head k A e,scheme.body k 0 (K 0) (l 0) e,scheme.body k 1 (K 1) (l 1) e)
  dec _ s c b _ := scheme.dec k s c b
  formatValid _ := true
  Salt := Bits (2*k)
  Seed := Bits (digestSize k)
  OutSalt := Bits (n k)
  CheckVal := Check.Seed (rawRows k) (count k)
  column v j i := v j (Check.ix _ _ i)
  TweakVal := Bits (tail k)
  tweak := FS.Growing.tweak k
  tweak_even := by intro g; exact Fin.cons_zero (α := fun _ : Fin (tail k + 1) => ZMod 2) 0 g
  OutSeed := Matrix.Seed (n k) (n k)
  outRow a j i := (Matrix.family (n k) (n k)).map a (Pi.single (split k i) 1) j
  w := answerSize k
  wb := digestSize k
  encRowPub := extend (bitsCode (aSize k)) _
  encShared := extend (bitsCode 0) _
  encKey := extend (bitsCode (keySize k)) _
  encPad := extend (bitsCode (n k * 2)) _
  encCheck := extend (gridCode (count k) (Check.size (rawRows k) (count k))) _
  encTweak := extend (bitsCode (tail k)) _
  encBit := extend bitCode _
  encMsg := extend (bitsCode (n k)) _
  encRowPub_injective := extend_inj _ _ (by unfold answerSize; simp only [bitsCode,bitCode,BitCode.pi,BitCode.zmod,Nat.mul_one]; omega)
  encShared_injective := extend_inj _ _ (by unfold answerSize; simp only [bitsCode,bitCode,BitCode.pi,BitCode.zmod,Nat.mul_one]; omega)
  encKey_injective := extend_inj _ _ (by unfold answerSize; simp only [bitsCode,bitCode,BitCode.pi,BitCode.zmod,Nat.mul_one]; omega)
  encPad_injective := extend_inj _ _ (by unfold answerSize; simp only [bitsCode,bitCode,BitCode.pi,BitCode.zmod,Nat.mul_one]; omega)
  encCheck_injective := extend_inj _ _ (by unfold answerSize gridCode; simp only [bitsCode,bitCode,BitCode.pi,BitCode.zmod,Nat.mul_one]; omega)
  encTweak_injective := extend_inj _ _ (by unfold answerSize; simp only [bitsCode,bitCode,BitCode.pi,BitCode.zmod,Nat.mul_one]; omega)
  encBit_injective := extend_inj _ _ (by change 1 ≤ answerSize k; unfold answerSize; omega)
  encMsg_injective := extend_inj _ _ (by unfold answerSize; simp only [bitsCode,bitCode,BitCode.pi,BitCode.zmod,Nat.mul_one]; omega)
  rowEnum := finCongr (Fintype.card_fin _).symm
  keyCode := bitsCode (keySize k)
  padCode := bitsCode (n k * 2)
  seedCode := bitsCode (digestSize k)
  saltCode := bitsCode (2*k)
  checkCode := BitCode.fin (count k) (Nat.clog 2 (count k)) (Nat.le_pow_clog Nat.one_lt_two _)
  labCode := bitsCode (label k)
  outSaltCode := bitsCode (n k)
  rowCtCode := ctCode k
  offsetCode := bitsCode 0

variable (k : ℕ)

def index : Fin (n k) × Fin 2 ≃ (batch k).Row :=
  finProdFinEquiv.trans (finCongr (Nat.mul_two (n k)))

def padEquiv : (batch k).Pad ≃+ Layout.Pad (Fin (n k)) where
  toFun v i j := v (finProdFinEquiv (i,j))
  invFun v t := Function.uncurry v (finProdFinEquiv.symm t)
  left_inv v := by funext i; exact congrArg v (finProdFinEquiv.apply_symm_apply i)
  right_inv v := by funext i j; simp
  map_add' _ _ := rfl

/-- The groups `Fin (n k)` are visited in index order. -/
def groupEnum : Fin (n k) ≃ Fin (Fintype.card (Fin (n k))) := finCongr (Fintype.card_fin _).symm

/-- The checks `Fin (count k)` are visited in index order. -/
def checkEnum : (batch k).Check ≃ Fin (Fintype.card (batch k).Check) :=
  finCongr (Fintype.card_fin _).symm

abbrev shape := Shape.four (batch k) (index k) (padEquiv k) (groupEnum k) (checkEnum k)

def enc : ProbComp (batch k).EncCoins := ProbComp.uniform (Bits (ecSize k))
def key : ProbComp (batch k).KeyCoins := ProbComp.uniform (Bits (kcSize k))
theorem enc_law : (enc k).eval = (batch k).encLaw := ProbComp.eval_uniform (Bits (ecSize k))
theorem key_law : (key k).eval = (batch k).keyLaw := ProbComp.eval_uniform (Bits (kcSize k))

/-- Reuse the conditional leftover-hash estimate for arbitrary fixed
matrix and sibling key. Only the OT dimensions have changed. -/
def rowBound : Receiver.Rows.RowHiding (batch k) :=
  let h := FS.Growing.rowHiding scheme k (statistical scheme k)
  { Tail := Tail k
    replaceTail := replace k
    dist := h.dist
    dist_nonneg := h.dist_nonneg
    dist_le_one := h.dist_le_one
    test_le := h.test_le
    replace_label := h.replace_label
    τ := rate k
    τ_nonneg := rate_nonneg k
    mean_sq := by
      intro A U b x Ds
      exact (h.mean_sq A U b x Ds).trans
        (pow_le_pow_left₀ h.τ_nonneg (statistical_le k) 2) }

private theorem erase (x : Head k) (a b a' b' v w : Tail k) :
    replace k 0 (replace k 1 (x,a,b) w) v =
    replace k 0 (replace k 1 (x,a',b') w) v := by
  simp [replace]

theorem both_tails : Passive.BothTails (batch k) (rowBound k) := by
  intro A DU K μ μ' D e v w
  exact erase k (scheme.head k A e) (scheme.body k 0 (K 0) (μ 0) e)
    (scheme.body k 1 (K 1) (μ 1) e) (scheme.body k 0 (K 0) (μ' 0) e)
    (scheme.body k 1 (K 1) (μ' 1) e) v w

end QromOT.BatchOT.Grouped.Lattice
