import QromOT.Efficiency.Honest.Normalize
import QromOT.Regev.Sizes

/-! Fixed-width network and tape fields for the growing binary row family. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace QromOT.BatchOT.Global.RegevField

open Cslib Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open FS.Growing CertifiedPartyUniform
open HonestQPTFrame (FieldWidths FieldValidity)
open CertifiedNetworkPorts (word)

variable (R : Row)

def D (k : ℕ) : CertifiedNetworkCodecs.Fields (params R k) where
  message := bitsCode (n k)
  outSeed := gridCode (n k) k
  checks := finCongr (Fintype.card_fin _).symm

/-- The odd label is represented by its free coordinates. -/
def oddEquiv (k : ℕ) : {Δ : (params R k).L // (params R k).π Δ = 1} ≃ Bits (tail k) where
  toFun x := Fin.tail x.val
  invFun x := ⟨Fin.cons 1 x, rfl⟩
  left_inv := by
    intro x
    apply Subtype.ext
    change Fin.cons 1 (Fin.tail x.val) = x.val
    let y : Bits (tail k + 1) := x.val
    have hx : y 0 = 1 := x.property
    change Fin.cons 1 (Fin.tail y) = y
    calc
      _ = Fin.cons (y 0) (Fin.tail y) := congrArg (fun b => Fin.cons b (Fin.tail y)) hx.symm
      _ = y := Fin.cons_self_tail y
  right_inv x := Fin.tail_cons _ _

def T (k : ℕ) : HonestQPTState.TapeFields (params R k) where
  odd := (bitsCode (tail k)).transfer (oddEquiv R k)
  encryption := bitsCode (ecSize k)
  keygen := bitsCode (kcSize k)

theorem pi_full {X : Type} (c : BitCode X) (h : Function.Surjective c.enc) (m : ℕ) :
    Function.Surjective (c.pi m).enc := by
  intro w
  choose a ha using fun i => h (BitCode.block w i)
  refine ⟨a,?_⟩
  rw [BitCode.pi_enc]
  rw [show (fun i => c.enc (a i)) = BitCode.block w from funext ha, BitCode.unblock_block]

theorem bit_full : Function.Surjective bitCode.enc := by
  intro w
  change Fin 1 → Bool at w
  cases h : w 0
  · exact ⟨0, funext fun j => by fin_cases j; exact h.symm⟩
  · exact ⟨1, funext fun j => by fin_cases j; exact h.symm⟩

theorem bits_full (m : ℕ) : Function.Surjective (bitsCode m).enc :=
  pi_full bitCode bit_full m

theorem messageFull (k : ℕ) : Function.Surjective (D R k).message.enc :=
  bits_full _

theorem outSeedFull (k : ℕ) : Function.Surjective (D R k).outSeed.enc :=
  pi_full _ (bits_full k) _

theorem oddFull (k : ℕ) : Function.Surjective (T R k).odd.enc :=
  (bits_full _).comp (oddEquiv R k).surjective

theorem fieldWidths : FieldWidths (params R) (D R) (T R) where
  rows := rows_ppt.of_enc_eq fun k => by simp [params]
  checks := checks_ppt.of_enc_eq fun k => by simp [params]
  n := n_ppt
  digest := digest_ppt
  label := bits_width_ppt label_ppt
  odd := bits_width_ppt tail_ppt
  encryption := bits_width_ppt ecSize_ppt
  keygen := bits_width_ppt kcSize_ppt
  salt := bits_width_ppt (unary_mul' (const 2) id')
  outSalt := bits_width_ppt n_ppt
  outSeed := width_pi (bits_width_ppt id') n_ppt
  offset := bits_width_ppt (const 0)
  rowCt := width_prod (bits_width_ppt uSize_ppt)
    (width_prod (bits_width_ppt vSize_ppt) (bits_width_ppt vSize_ppt))
  key := bits_width_ppt keySize_ppt
  pad := bits_width_ppt n_ppt
  seed := bits_width_ppt digest_ppt
  message := bits_width_ppt n_ppt

theorem valid_full {X : ℕ → Type} {c : ∀ k, BitCode (X k)}
    (w : HasWidth c) (h : ∀ k, Function.Surjective (c k).enc) : HasValidation c := by
  have hk : ComputableInPolyTime (Prod.fst : SizedWord → ℕ) encSizedWord encUnary :=
    ComputableInPolyTime.fst _ _
  have hs : ComputableInPolyTime (Prod.snd : SizedWord → List Bool) encSizedWord encBits :=
    ComputableInPolyTime.snd _ _
  unfold HasValidation
  apply (decide_eq' (length_bits_comp hs) (w.comp hk)).of_enc_eq
  rintro ⟨k, bits⟩
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, inCode_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact (congrArg List.length hx).symm.trans (length_word _ _)
  · intro eq
    obtain ⟨x, hx⟩ := h k (CertifiedSetupWords.getWord (c k).width bits)
    exact ⟨x, (congrArg List.ofFn hx).trans (ofFn_getWord eq)⟩

theorem fieldValidity : FieldValidity (params R) (D R) (T R) where
  label := valid_full (fieldWidths R).label fun _ => bits_full _
  odd := valid_full (fieldWidths R).odd (oddFull R)
  encryption := valid_full (fieldWidths R).encryption fun _ => bits_full _
  keygen := valid_full (fieldWidths R).keygen fun _ => bits_full _
  salt := valid_full (fieldWidths R).salt fun _ => bits_full _
  outSalt := valid_full (fieldWidths R).outSalt fun _ => bits_full _
  outSeed := valid_full (fieldWidths R).outSeed (outSeedFull R)
  offset := valid_full (fieldWidths R).offset fun _ => bits_full _
  rowCt := valid_prod (valid_full (bits_width_ppt uSize_ppt) fun _ => bits_full _)
    (valid_prod (valid_full (bits_width_ppt vSize_ppt) fun _ => bits_full _)
      (valid_full (bits_width_ppt vSize_ppt) fun _ => bits_full _) (bits_width_ppt vSize_ppt))
    (bits_width_ppt uSize_ppt)
  key := valid_full (fieldWidths R).key fun _ => bits_full _
  pad := valid_full (fieldWidths R).pad fun _ => bits_full _
  seed := valid_full (fieldWidths R).seed fun _ => bits_full _
  message := valid_full (fieldWidths R).message (messageFull R)

end QromOT.BatchOT.Global.RegevField
