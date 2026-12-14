import QromOT.Efficiency.Oracle.Hash.Native
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

namespace QromOT.BatchOT.CertifiedHash
open Cslib Turing.MultiTapeTM
open scoped BigOperators

variable {P : Params} {Sid : Type} {s : ℕ}

def domainAddressWidth (sid : Sid ↪ BitString s) (C : Codecs P) (d : queryDomain) : ℕ :=
  if d.1 then ((C d.2).withSession sid).addressWidth else (C d.2).addressWidth

/-- Every bank entry has one modulus and one coefficient list, with explicit framing. -/
theorem domainQuery_lengths (sid : Sid ↪ BitString s) (C : Codecs P)
    {k : Bool → ℕ} (seeds : DomainSeed sid C k) (d : queryDomain) :
    let w := domainWidth sid C d
    let a := domainAddressWidth sid C d
    let b := (C d.2).replyWidth
    let q := domainQuery sid C seeds d
    q.2.1.length = w + 1 ∧
      (encList encBits q.2.2).length = k d.1 * (2 * w + 1) ∧
      (queryEncoding q).length = 4 * a + 2 * w + 2 * b + 6 + k d.1 * (2 * w + 1) := by
  rcases d with ⟨_ | _, i⟩
  · let c := C i
    have hw : c.fieldWidth ≠ 0 := by unfold c Coordinates.fieldWidth; omega
    have h := seededQuery_lengths hw c.replyWidth (seeds (false, i))
    exact ⟨h.1, h.2, addressQuery_encoding_length hw _ _ _⟩
  · let c := (C i).withSession sid
    have hw : c.fieldWidth ≠ 0 := by unfold c Coordinates.fieldWidth; omega
    have h := seededQuery_lengths hw c.replyWidth (seeds (true, i))
    exact ⟨h.1, h.2, addressQuery_encoding_length hw _ _ _⟩

/-- Coefficient bits, separate from deterministic per-word framing. -/
noncomputable def bankRandomBits (sid : Sid ↪ BitString s) (C : Codecs P) (k : Bool → ℕ) : ℕ :=
  ∑ i : Fin 22, k (domainIndex.symm i).1 * domainWidth sid C (domainIndex.symm i)

private theorem domainWidth_ne_zero (sid : Sid ↪ BitString s) (C : Codecs P)
    (d : queryDomain) : domainWidth sid C d ≠ 0 := by
  rcases d with ⟨_ | _, i⟩ <;> simp [domainWidth, Coordinates.fieldWidth]

private noncomputable def bankBitIndex (sid : Sid ↪ BitString s) (C : Codecs P)
    (k : Bool → ℕ) :
    Fin (bankRandomBits sid C k) ≃ (Σ d : queryDomain, Fin (k d.1 * domainWidth sid C d)) :=
  finSigmaFinEquiv.symm.trans
    (Equiv.sigmaCongrLeft (β := fun d => Fin (k d.1 * domainWidth sid C d)) domainIndex.symm)

set_option maxHeartbeats 1200000 in
/-- One tape samples the independent coefficients of both banks exactly. -/
noncomputable def bankSeedTape (sid : Sid ↪ BitString s) (C : Codecs P) (k : Bool → ℕ) :
    BitString (bankRandomBits sid C k) ≃ DomainSeed sid C k where
  toFun tape d :=
    seedTape (domainWidth_ne_zero sid C d) fun j => tape ((bankBitIndex sid C k).symm ⟨d, j⟩)
  invFun seed j :=
    let d := bankBitIndex sid C k j
    (seedTape (domainWidth_ne_zero sid C d.1)).symm (seed d.1) d.2
  left_inv tape := by
    funext j
    simp
  right_inv seed := by
    funext d
    let unpack : (Σ e : queryDomain, Fin (k e.1 * domainWidth sid C e)) → Bool :=
      fun e => (seedTape (domainWidth_ne_zero sid C e.1)).symm (seed e.1) e.2
    change (seedTape (domainWidth_ne_zero sid C d))
      (fun j => unpack (bankBitIndex sid C k ((bankBitIndex sid C k).symm ⟨d, j⟩))) = seed d
    exact (congrArg (seedTape (domainWidth_ne_zero sid C d))
      (funext fun j => congrArg unpack ((bankBitIndex sid C k).apply_symm_apply ⟨d, j⟩))).trans
        ((seedTape (w := domainWidth sid C d) (k := k d.1) (domainWidth_ne_zero sid C d)).apply_symm_apply (seed d))

theorem bankSeedTape_uniform (sid : Sid ↪ BitString s) (C : Codecs P) (k : Bool → ℕ) :
    (Cslib.Probability.PMF.uniformOfFintype (BitString (bankRandomBits sid C k))).map
      (bankSeedTape sid C k) = Cslib.Probability.PMF.uniformOfFintype (DomainSeed sid C k) :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv _

/-- Both banks together use at most twenty-two modulus words. -/
theorem nativeBank_modulus_budget (sid : Sid ↪ BitString s) (C : Codecs P)
    {k : Bool → ℕ} (seeds : DomainSeed sid C k) {W : ℕ}
    (hw : ∀ d, domainWidth sid C d ≤ W) :
    ∑ i : Fin 22, (domainQuery sid C seeds (domainIndex.symm i)).2.1.length ≤ 22 * (W + 1) := by
  calc
    _ ≤ ∑ i : Fin 22, (W + 1) := Finset.sum_le_sum fun i _ => by
      rw [(domainQuery_lengths sid C seeds (domainIndex.symm i)).1]
      exact Nat.add_le_add_right (hw _) _
    _ = _ := by simp

theorem nativeBank_random_budget (sid : Sid ↪ BitString s) (C : Codecs P)
    (k : Bool → ℕ) {W K : ℕ} (hw : ∀ d, domainWidth sid C d ≤ W) (hk : ∀ b, k b ≤ K) :
    bankRandomBits sid C k ≤ 22 * (K * W) := by
  unfold bankRandomBits
  calc
    _ ≤ ∑ i : Fin 22, K * W := Finset.sum_le_sum fun i _ => Nat.mul_le_mul (hk _) (hw _)
    _ = _ := by simp

/-- Polynomial bound on the entire framed bank, including both sets of moduli. -/
theorem nativeBank_encoding_budget (sid : Sid ↪ BitString s) (C : Codecs P)
    {k : Bool → ℕ} (seeds : DomainSeed sid C k) {A W B K : ℕ}
    (ha : ∀ d, domainAddressWidth sid C d ≤ A) (hw : ∀ d, domainWidth sid C d ≤ W)
    (hb : ∀ i, (C i).replyWidth ≤ B) (hk : ∀ b, k b ≤ K) :
    (encList queryEncoding (nativeBank sid C seeds)).length ≤
      22 * (2 * (4 * A + 2 * W + 2 * B + 6 + K * (2 * W + 1)) + 1) := by
  rw [← nativeBank_length sid C seeds]
  apply length_encList_le
  intro q hq
  rw [nativeBank, List.mem_ofFn] at hq
  obtain ⟨i, rfl⟩ := hq
  rw [(domainQuery_lengths sid C seeds (domainIndex.symm i)).2.2]
  have h := Nat.mul_le_mul (hk (domainIndex.symm i).1)
    (show 2 * domainWidth sid C (domainIndex.symm i) + 1 ≤ 2 * W + 1 by
      have := hw (domainIndex.symm i); omega)
  have := ha (domainIndex.symm i)
  have := hw (domainIndex.symm i)
  have := hb (domainIndex.symm i).2
  omega

end QromOT.BatchOT.CertifiedHash
