module

public import EchoOT.BatchOT.Soft169.Instance
public import EchoOT.BatchOT.Receiver.Hiding169
public import EchoOT.BatchOTq.Receiver.Case
public import EchoOT.BatchOTq.Final.Batch169.Instance

/-!
# Quantum receiver simulation for the soft-decoder profile

The generic row-switch proof requires a single distance that bounds all
labels for a fixed pair of keys. Translating the two tails reduces every
label to zero under the same test. The squared distance then follows from
the concrete fresh-key hiding theorem. This case never uses honest decoding.
-/

@[expose] public noncomputable section

namespace EchoOT.BatchOT.Soft169.Receiver

open Finset Cslib Cslib.Probability.PMF
open Fintype (card)
open scoped BigOperators
open EchoOT.BatchOT.Soft169.Ring (q R)
open Cipher (Tape Cu Cv Ret retained tailF tailCt head)
open SecondMoment (realC idealC tvC)
open EchoOT.BatchOT.Receiver.Hiding169 (zmod2_one_add_one zmod2_one_ne_zero zmod2_add_one_ne
  expect_fst sum_realC_mul sum_idealC_mul sum_realC sum_idealC abs_sum_sub_le tvC_le_one tvC_nonneg)
open EchoOT.BatchOTq.Receiver.Rows (RowHiding)

/-- One tail, `ℤ₆³¹⁷`. -/
abbrev Tail := Fin 317 → ZMod 6

/-- Replace the tail of branch `h` by `v`. -/
def replaceTail (h : ZMod 2) (ct : RowCt) (v : Tail) : RowCt :=
  if h = 0 then (ct.1, v, ct.2.2) else (ct.1, ct.2.1, v)

/-- Reassemble a row ciphertext from the retained part (head, sibling tail) and the target tail
of branch `h`. -/
def assemble (h : ZMod 2) (p : Ret × Tail) : RowCt :=
  if h = 0 then (p.1.1, p.2, p.1.2) else (p.1.1, p.1.2, p.2)

/-- The variation distance at keys `k` and offsets `D` of target branch `h`, at the zero
label: `tvC` of the retained part with sibling key `k (h + 1)` and offset `D (h + 1)` and the
target tail with key and offset `(k h, D h)`. -/
def dist (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (D : ZMod 2 → Fin 317 → ZMod q) (h : ZMod 2) : ℝ :=
  tvC (retained A DU (k (h + 1)) (D (h + 1)) 0) (tailF 0) (k h, D h)

/-- Split the encryption coins into tape, retained coins and target coins for target `0`. -/
def split0 : EncCoins ≃ Tape × Cu × Cv where
  toFun c := (c.1, (c.2.1, c.2.2.2), c.2.2.1)
  invFun x := (x.1, x.2.1.1, x.2.2, x.2.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Split the encryption coins into tape, retained coins and target coins for target `1`. -/
def split1 : EncCoins ≃ Tape × Cu × Cv where
  toFun c := (c.1, (c.2.1, c.2.2.1), c.2.2.2)
  invFun x := (x.1, x.2.1.1, x.2.1.2, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The split coins of target branch `h`. -/
def split (h : ZMod 2) : EncCoins ≃ Tape × Cu × Cv := if h = 0 then split0 else split1

theorem encrypt_split (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (μ : ZMod 2 → Word) (D : ZMod 2 → Fin 317 → ZMod q) (h : ZMod 2) (c : EncCoins) :
    encrypt A DU k μ D c = assemble h
      (retained A DU (k (h + 1)) (D (h + 1)) (μ (h + 1)) (split h c).1 (split h c).2.1,
        tailF (μ h) (k h, D h) (split h c).1 (split h c).2.2) := by
  rcases zmod2_cases h with rfl | rfl
  · simp only [split, assemble, ite_true, zero_add]
    rfl
  · simp only [split, assemble, zmod2_one_ne_zero, ite_false, zmod2_one_add_one]
    rfl

/-- The honest row integrates a test against the real law. -/
theorem expect_encrypt (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (μ : ZMod 2 → Word) (D : ZMod 2 → Fin 317 → ZMod q) (h : ZMod 2) (f : RowCt → ℝ) :
    𝔼 c : EncCoins, f (encrypt A DU k μ D c) =
      ∑ p, realC (retained A DU (k (h + 1)) (D (h + 1)) (μ (h + 1))) (tailF (μ h)) (k h, D h) p *
        f (assemble h p) := by
  rw [sum_realC_mul]
  simp only [encrypt_split A DU k μ D h]
  exact Fintype.expect_equiv (split h) _ _ fun _ => rfl

/-- The replaced row integrates a test against the ideal law. -/
theorem expect_replace (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (μ : ZMod 2 → Word) (D : ZMod 2 → Fin 317 → ZMod q) (h : ZMod 2) (f : RowCt → ℝ) :
    𝔼 c : EncCoins, 𝔼 v : Tail, f (replaceTail h (encrypt A DU k μ D c) v) =
      ∑ p, idealC (V := Tail) (retained A DU (k (h + 1)) (D (h + 1)) (μ (h + 1))) p *
        f (assemble h p) := by
  rw [sum_idealC_mul]
  set g := retained A DU (k (h + 1)) (D (h + 1)) (μ (h + 1))
  have e : ∀ c : EncCoins, ∀ v, replaceTail h (encrypt A DU k μ D c) v =
      assemble h (g (split h c).1 (split h c).2.1, v) := by
    intro c v
    rcases zmod2_cases h with rfl | rfl
    · simp only [g, split, assemble, replaceTail, ite_true, zero_add]
      rfl
    · simp only [g, split, assemble, replaceTail, zmod2_one_ne_zero, ite_false, zmod2_one_add_one]
      rfl
  simp only [e]
  rw [Fintype.expect_equiv (split h) _ (fun x => 𝔼 v : Tail, f (assemble h (g x.1 x.2.1, v)))
    fun _ => rfl]
  rw [← expect_fst (β := Cv) (fun a : Tape × Cu => 𝔼 v : Tail, f (assemble h (g a.1 a.2, v)))]
  exact Fintype.expect_equiv (Equiv.prodAssoc Tape Cu Cv).symm _ _ fun _ => rfl

/-! ### Words shift the tails -/

/-- The shift of a tail by label `μ` relative to the zero label. -/
def lshift (μ : Word) : Tail := 3 • Cipher.code μ - 3 • Cipher.code 0

/-- Shift both tails by the labels `μ`. -/
def shift (μ : ZMod 2 → Word) (ct : RowCt) : RowCt :=
  (ct.1, ct.2.1 + lshift (μ 0), ct.2.2 + lshift (μ 1))

theorem tailCt_label (P : Fin 3 → R) (D : Fin 317 → ZMod q) (μ : Word) (y : Tape)
    (J : Cv) : tailCt P D μ y J = tailCt P D 0 y J + lshift μ := by
  simp only [tailCt, lshift]
  abel

/-- The labels enter the row by a fixed shift of the two tails. -/
theorem encrypt_eq_shift (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R)
    (k : ZMod 2 → Fin 3 → R) (μ : ZMod 2 → Word) (D : ZMod 2 → Fin 317 → ZMod q)
    (c : EncCoins) : encrypt A DU k μ D c = shift μ (encrypt A DU k 0 D c) := by
  simp only [encrypt, Cipher.rowCt, shift, Pi.zero_apply]
  rw [tailCt_label _ _ (μ 0), tailCt_label _ _ (μ 1)]

theorem replaceTail_shift (μ : ZMod 2 → Word) (h : ZMod 2) (ct : RowCt) (v : Tail) :
    replaceTail h (shift μ ct) v = shift μ (replaceTail h ct (v - lshift (μ h))) := by
  rcases zmod2_cases h with rfl | rfl
  · simp only [replaceTail, shift, ite_true, sub_add_cancel]
  · simp only [replaceTail, shift, zmod2_one_ne_zero, ite_false, sub_add_cancel]

/-! ### The test bound -/

/-- **Test bound.** At every label, a `[0, 1]`-valued test separates the honest row from the row
with the tail of branch `h` replaced by a uniform tail by at most `dist`. -/
theorem test_le (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (μ : ZMod 2 → Word) (D : ZMod 2 → Fin 317 → ZMod q) (h : ZMod 2) (f : RowCt → ℝ)
    (h0 : ∀ c, 0 ≤ f c) (h1 : ∀ c, f c ≤ 1) :
    |𝔼 c : EncCoins, f (encrypt A DU k μ D c) -
      𝔼 c : EncCoins, 𝔼 v : Tail, f (replaceTail h (encrypt A DU k μ D c) v)| ≤
      dist A DU k D h := by
  set f' : RowCt → ℝ := fun ct => f (shift μ ct)
  have e1 : ∀ c, f (encrypt A DU k μ D c) = f' (encrypt A DU k 0 D c) := fun c => by
    simp only [f', encrypt_eq_shift A DU k μ D c]
  have e2 : ∀ c, 𝔼 v : Tail, f (replaceTail h (encrypt A DU k μ D c) v) =
      𝔼 v : Tail, f' (replaceTail h (encrypt A DU k 0 D c) v) := fun c => by
    simp only [f', encrypt_eq_shift A DU k μ D c, replaceTail_shift]
    exact Fintype.expect_equiv (Equiv.subRight (lshift (μ h))) _ _ fun _ => rfl
  simp only [e1, e2]
  rw [expect_encrypt A DU k 0 D h, expect_replace A DU k 0 D h]
  exact abs_sum_sub_le _ _ _ (by rw [sum_realC, sum_idealC]) (fun _ => h0 _) (fun _ => h1 _)

/-- The replaced row does not depend on the label of the replaced branch. -/
theorem replace_label (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (k : ZMod 2 → Fin 3 → R)
    (μ μ' : ZMod 2 → Word) (D : ZMod 2 → Fin 317 → ZMod q) (h : ZMod 2) (e : EncCoins)
    (v : Tail) (hμ : μ (h + 1) = μ' (h + 1)) :
    replaceTail h (encrypt A DU k μ D e) v = replaceTail h (encrypt A DU k μ' D e) v := by
  rcases zmod2_cases h with rfl | rfl
  · rw [zero_add] at hμ
    simp only [replaceTail, ite_true, encrypt, Cipher.rowCt, hμ]
  · rw [zmod2_one_add_one] at hμ
    simp only [replaceTail, zmod2_one_ne_zero, ite_false, encrypt, Cipher.rowCt, hμ]


theorem mean_sq (A : Matrix (Fin 3) (Fin 2) R) (DU : Fin 2 → R) (h : ZMod 2) (k : Fin 3 → R)
    (Ds : Fin 317 → ZMod q) :
    𝔼 x : Fin 3 → R, 𝔼 Dh : Fin 317 → ZMod q,
      dist A DU (fun a => if a = h then x else k) (fun a => if a = h then Dh else Ds) h ^ 2 ≤
        (1 / (2 : ℝ)^211)^2 := by
  simp only [dist, zmod2_add_one_ne, ite_true, ite_false]
  have hp := Finset.expect_product' (univ : Finset (Fin 3 → R))
    (univ : Finset (Fin 317 → ZMod q))
    (fun x Dh => tvC (retained A DU k Ds 0) (tailF 0) (x,Dh) ^ 2)
  rw [Finset.univ_product_univ] at hp
  rw [← hp, div_pow, one_pow, ← pow_mul]
  exact Cipher.mean_sq_tail_hiding A DU k Ds 0 0

/-- The all-label hiding certificate for the actual 130-bin head and six-bin tails. -/
def rowHiding (encode : Label → Word) (decode : (Fin 317 → ℤ) → Label) :
    RowHiding (batchWith encode decode) where
  Tail := Tail
  replaceTail := replaceTail
  dist := dist
  dist_nonneg _ _ _ _ _ := tvC_nonneg _ _ _
  dist_le_one _ _ _ _ _ := tvC_le_one _ _ _
  test_le A DU k μ D h f h0 h1 := by
    let P := batchWith encode decode
    have e1 : average P.encLaw (fun e => f (P.encrypt A DU k μ D e)) =
        𝔼 c : EncCoins, f (encrypt A DU k (encode ∘ μ) D c) := average_uniform (X := EncCoins) _
    have e2 : average P.encLaw
        (fun e => 𝔼 v : Tail, f (replaceTail h (P.encrypt A DU k μ D e) v)) =
        𝔼 c : EncCoins, 𝔼 v : Tail, f (replaceTail h (encrypt A DU k (encode ∘ μ) D c) v) :=
      average_uniform (X := EncCoins) _
    have := test_le A DU k (encode ∘ μ) D h f h0 h1
    rw [← e1, ← e2] at this
    exact this
  replace_label A DU k μ μ' D h e v hμ :=
    replace_label A DU k (encode ∘ μ) (encode ∘ μ') D h e v (congrArg encode hμ)
  τ := 1 / (2:ℝ)^211
  τ_nonneg := by positivity
  mean_sq := mean_sq

open EchoOT.BatchOTq

/-- A quantum corrupt receiver is simulated for every encoding and total decoder.
The true main-oracle and packet-oracle query counts enter the bound through
`receiverBound`, with the concrete value `τ = 1/2^211`. -/
theorem receiver_case (encode : Label → Word) (decode : (Fin 317 → ℤ) → Label) :
    let P := batchWith encode decode
    let encS : ProbComp P.EncCoins := ProbComp.uniform EncCoins
    let keyS : ProbComp P.KeyCoins := ProbComp.uniform KeyCoins
    ReceiverCase P encS keyS (BatchOTq.Receiver.Sim.simR P (BatchOTq.Receiver.Glue.rowsPart P encS))
      (BatchOTq.Receiver.Case.receiverBound P (rowHiding encode decode)) :=
  BatchOTq.Receiver.Case.receiverCase _ _ (ProbComp.eval_uniform EncCoins) (rowHiding encode decode)

end EchoOT.BatchOT.Soft169.Receiver
