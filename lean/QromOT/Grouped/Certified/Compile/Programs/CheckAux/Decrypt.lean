import QromOT.Grouped.Certified.Compile.Programs.CheckAux.Plumb
import QromOT.Grouped.Certified.Compile.Kernel.Regev
import QromOT.Grouped.Certified.Honest.StateAux.Tapes
import QromOT.Grouped.Check

/-! # X1p3: `readPad` and `decrypt` compiled

At the masked codec of `shape k`, `Reads.readPad i a (output v)` is one `.pad` fetch
(`LayoutKernel.readPad_output`) and `unpack J v w = w + J v`, so

`Reads.decrypt r L DU i = (fun m => mask L i a + m) <$> fetch .pad (i, a, dec (r.key i) ct b)`

with `a = r.choice i`, the head `ct = L.heads i (a 0)` and the branch bit `b = a 1`
(`decrypt_eq`). The words:

* receiver tape `word (State.receiver k) r`: the choices (`n k` blocks of two bits) first, then
  the key coins (`choiceAt`, `keyAt`);
* body `word (Wire.body k) L` (`= word (inputCode k .bind) L`): salt (`2 k` bits), two empty
  offsets, the heads (`headsCode k`), the masks (`masksCode k`) (`headAt`, `maskAt`).

`decInWord` computes the `.pad` input word, `decOutWord` the result. `Compiled.decrypt` is the
compiled form for any fetcher, with the receiver tape, the body and the group given by
polynomial-time words; the decryption share `DU` is unused by `batch k`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.SimQPT (WordStage)
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word word_prod width_pi)
open FS.Growing FourWay
open QromOT.BatchOT.Global.RegevField (indexValue indexValue_ppt indexValue_fin)
open FourWay.LayoutKernel (blockWord blockWord_ppt block_pi branchIndex branchIndex_ppt
  branches_block digit_getD xorWord xorWord_ppt labels_add bits_width')
open FourWay.RegevWord (decWord decWord_ppt decWord_exact)
open FS.Asym.Narrow.Overlay.Sender.Delivery (branchBit)

namespace CheckAux

/-! ### Codes of the body fields -/

/-- The ciphertext heads: two per group. -/
abbrev headsCode (k : ℕ) : BitCode ((shape k).G → (shape k).H → (batch k).RowCt) :=
  ((batch k).rowCtCode.pi 2).pi (n k)

/-- The masked label pairs: one per group and branch. -/
abbrev masksCode (k : ℕ) : BitCode ((shape k).G → (shape k).A → (shape k).codec.Extra) :=
  (Wire.branches ((batch k).labCode.pi 2)).pi (n k)

/-- The mask of group `i` and branch `a`. -/
def maskOf {k : ℕ} (L : (shape k).Body) (i : Fin (n k)) (a : Layout.Digit) : Fin 2 → (batch k).L :=
  L.2.2.2.2 i a

theorem body_word (k : ℕ) (L : (shape k).Body) :
    word (Wire.body k) L = word (batch k).saltCode L.1 ++ (word (batch k).offsetCode L.2.1 ++
      (word (batch k).offsetCode L.2.2.1 ++ (word (headsCode k) L.2.2.2.1 ++
        word (masksCode k) L.2.2.2.2))) := by
  have h := word_prod (headsCode k) (masksCode k) L.2.2.2
  simp only [Wire.body, word_prod]
  rw [← h]

theorem body_drop_salt (k : ℕ) (L : (shape k).Body) :
    (word (Wire.body k) L).drop (2 * k) =
      word (headsCode k) L.2.2.2.1 ++ word (masksCode k) L.2.2.2.2 := by
  have h0 : ∀ x : (batch k).Offset, word (batch k).offsetCode x = [] := fun x =>
    List.eq_nil_of_length_eq_zero (by rw [length_word]; exact bits_width' 0)
  rw [body_word, h0, h0, List.nil_append, List.nil_append]
  exact List.drop_left' (by rw [length_word]; exact bits_width' _)

theorem body_drop_heads (k : ℕ) (L : (shape k).Body) :
    (word (Wire.body k) L).drop (2 * k + (headsCode k).width) = word (masksCode k) L.2.2.2.2 := by
  rw [← List.drop_drop, body_drop_salt]
  exact List.drop_left' (length_word _ _)

theorem receiver_word (k : ℕ) (r : (shape k).Receiver) :
    word (State.receiver k) r = word (State.rcvChoice k) r.choice ++
      (word (State.rcvKey k) r.key ++ word ((State.rcvPad k).prod ((State.rcvPad k).prod
        (State.rcvMatrix k))) (r.z, r.l, r.matrix)) := by
  change word (State.receiverTuple k) (r.choice, r.key, r.z, r.l, r.matrix) = _
  simp only [State.receiverTuple, word_prod]

theorem rcvChoice_length (k : ℕ) (c : Fin (n k) → Layout.Digit) :
    (word (State.rcvChoice k) c).length = n k * 2 := by
  rw [length_word]
  change n k * (bitsCode 2).width = _
  rw [bits_width']

/-! ### Word kernels -/

/-- The branch of group `gi` from the receiver tape word. -/
def choiceAt (rw : List Bool) (gi : ℕ) : List Bool := blockWord 2 gi rw

/-- The key coins of group `gi` from the receiver tape word. -/
def keyAt (k : ℕ) (rw : List Bool) (gi : ℕ) : List Bool :=
  blockWord (kcSize k) gi (rw.drop (n k * 2))

/-- Head `hb` of group `gi` from the body word. -/
def headAt (k : ℕ) (Lw : List Bool) (gi hb : ℕ) : List Bool :=
  blockWord (batch k).rowCtCode.width hb
    (blockWord ((batch k).rowCtCode.pi 2).width gi (Lw.drop (2 * k)))

/-- The mask of group `gi` and the branch word `aw` from the body word. -/
def maskAt (k : ℕ) (Lw : List Bool) (gi : ℕ) (aw : List Bool) : List Bool :=
  blockWord ((batch k).labCode.pi 2).width (branchIndex aw)
    (blockWord (Wire.branches ((batch k).labCode.pi 2)).width gi
      (Lw.drop (2 * k + (headsCode k).width)))

theorem digit_getD0 (a : Layout.Digit) : (word digitCode a).getD 0 false = branchBit (a 0) :=
  digit_getD a 0

theorem digit_getD1 (a : Layout.Digit) : (word digitCode a).getD 1 false = branchBit (a 1) :=
  digit_getD a 1

theorem choiceAt_exact (k : ℕ) (r : (shape k).Receiver) (i : Fin (n k)) :
    choiceAt (word (State.receiver k) r) i = word digitCode (r.choice i) := by
  unfold choiceAt
  rw [receiver_word, blockWord_append _ _ _ _ (by rw [rcvChoice_length]; omega)]
  have h := block_pi digitCode r.choice i
  rwa [show digitCode.width = 2 from bits_width' 2] at h

theorem keyAt_exact (k : ℕ) (r : (shape k).Receiver) (i : Fin (n k)) :
    keyAt k (word (State.receiver k) r) i = word (bitsCode (kcSize k)) (r.key i) := by
  unfold keyAt
  rw [receiver_word, List.drop_left' (rcvChoice_length k _), blockWord_append]
  · have h := block_pi (bitsCode (kcSize k)) r.key i
    rwa [bits_width'] at h
  · rw [length_word]
    change _ ≤ n k * (bitsCode (kcSize k)).width
    rw [bits_width']
    nlinarith [i.isLt]

theorem headAt_exact (k : ℕ) (L : (shape k).Body) (i : Fin (n k)) (h : ZMod 2) :
    headAt k (word (Wire.body k) L) i h.val = word (batch k).rowCtCode (L.2.2.2.1 i h) := by
  unfold headAt
  rw [body_drop_salt, blockWord_append]
  · have h1 : blockWord ((batch k).rowCtCode.pi 2).width i (word (headsCode k) L.2.2.2.1) =
        word ((batch k).rowCtCode.pi 2) (L.2.2.2.1 i) := block_pi _ _ i
    rw [h1]
    exact block_pi _ (L.2.2.2.1 i) h
  · rw [length_word]
    change _ ≤ (((batch k).rowCtCode.pi 2).pi (n k)).width
    simp only [BitCode.pi_width]
    nlinarith [i.isLt]

theorem maskAt_exact (k : ℕ) (L : (shape k).Body) (i : Fin (n k)) (a : Layout.Digit) :
    maskAt k (word (Wire.body k) L) i (word digitCode a) =
      word ((batch k).labCode.pi 2) (maskOf L i a) := by
  unfold maskAt
  rw [body_drop_heads]
  have h1 : blockWord (Wire.branches ((batch k).labCode.pi 2)).width i
      (word (masksCode k) L.2.2.2.2) =
        word (Wire.branches ((batch k).labCode.pi 2)) (L.2.2.2.2 i) := block_pi _ _ i
  rw [h1]
  exact branches_block _ (L.2.2.2.2 i) a

/-- The `.pad` input word of `decrypt`: input `(k, receiver tape, body, group)`. -/
def decInWord (k : ℕ) (rw Lw iw : List Bool) : List Bool :=
  iw ++ (choiceAt rw (indexValue (n k) iw) ++
    decWord k ((choiceAt rw (indexValue (n k) iw)).getD 1 false)
      (keyAt k rw (indexValue (n k) iw))
      (headAt k Lw (indexValue (n k) iw)
        (if (choiceAt rw (indexValue (n k) iw)).getD 0 false then 1 else 0)))

/-- The result of `decrypt`: input `(k, receiver tape, body, group, pad answer)`. -/
def decOutWord (k : ℕ) (rw Lw iw mw : List Bool) : List Bool :=
  xorWord (2 * label k) (maskAt k Lw (indexValue (n k) iw) (choiceAt rw (indexValue (n k) iw))) mw

theorem branch_val (x : ZMod 2) : (if branchBit x then 1 else 0) = x.val := by
  fin_cases x <;> rfl

/-- The decrypted pad seed of group `i`. -/
def decSeed {k : ℕ} (r : (shape k).Receiver) (L : (shape k).Body) (i : Fin (n k)) : (batch k).L :=
  Regev.scheme.dec k (r.key i) (L.2.2.2.1 i (r.choice i 0)) (r.choice i 1)

theorem decInWord_exact (k : ℕ) (r : (shape k).Receiver) (L : (shape k).Body) (i : Fin (n k)) :
    decInWord k (word (State.receiver k) r) (word (Wire.body k) L) (word (groupCode k) i) =
      word (inputCode k .pad) (i, r.choice i, decSeed r L i) := by
  have hi : indexValue (n k) (word (groupCode k) i) = i := indexValue_fin _ _ _ i
  unfold decInWord
  rw [hi, choiceAt_exact, keyAt_exact, digit_getD0, digit_getD1, branch_val, headAt_exact]
  have hd := decWord_exact k (r.key i) (L.2.2.2.1 i (r.choice i 0)) (r.choice i 1)
  have h1 := word_prod (groupCode k) (digitCode.prod (bitsCode (label k)))
    (i, r.choice i, decSeed r L i)
  have h2 := word_prod digitCode (bitsCode (label k)) (r.choice i, decSeed r L i)
  refine Eq.trans ?_ (h1.trans (congrArg (word (groupCode k) i ++ ·) h2)).symm
  exact congrArg (fun z => word (groupCode k) i ++ (word digitCode (r.choice i) ++ z)) hd

theorem decOutWord_exact (k : ℕ) (r : (shape k).Receiver) (L : (shape k).Body) (i : Fin (n k))
    (m : Fin 2 → (batch k).L) :
    decOutWord k (word (State.receiver k) r) (word (Wire.body k) L) (word (groupCode k) i)
        (word ((batch k).labCode.pi 2) m) =
      word ((batch k).labCode.pi 2) (maskOf L i (r.choice i) + m) := by
  have hi : indexValue (n k) (word (groupCode k) i) = i := indexValue_fin _ _ _ i
  unfold decOutWord
  rw [hi, choiceAt_exact, maskAt_exact]
  exact labels_add k _ m

section PPT
variable {I : Type} {e : I ↪ List Bool} {k : I → ℕ} {rw Lw iw mw : I → List Bool}

theorem decInWord_ppt (hk : ComputableInPolyTime k e encUnary)
    (hr : ComputableInPolyTime rw e encBits) (hL : ComputableInPolyTime Lw e encBits)
    (hi : ComputableInPolyTime iw e encBits) :
    ComputableInPolyTime (fun x => decInWord (k x) (rw x) (Lw x) (iw x)) e encBits := by
  have hg := indexValue_ppt (n_ppt.comp hk) hi
  have ha : ComputableInPolyTime (fun x => choiceAt (rw x) (indexValue (n (k x)) (iw x))) e encBits :=
    blockWord_ppt (const 2) hg hr
  have hkey : ComputableInPolyTime (fun x => keyAt (k x) (rw x) (indexValue (n (k x)) (iw x)))
      e encBits :=
    blockWord_ppt (kcSize_ppt.comp hk) hg
      (bitsDropWithInput hr (unary_mul' (n_ppt.comp hk) (const 2)))
  have hb0 : ComputableInPolyTime (fun x =>
      if (choiceAt (rw x) (indexValue (n (k x)) (iw x))).getD 0 false then 1 else 0) e encUnary :=
    (bitsGetDWithInput ha (const 0) false).ite (const 1) (const 0)
  have hct : ComputableInPolyTime (fun x => (batch (k x)).rowCtCode.width) e encUnary :=
    Wire.width_ct.comp hk
  have hct2 : ComputableInPolyTime (fun x => ((batch (k x)).rowCtCode.pi 2).width) e encUnary :=
    (width_pi Wire.width_ct (const 2)).comp hk
  have hhead : ComputableInPolyTime (fun x => headAt (k x) (Lw x) (indexValue (n (k x)) (iw x))
      (if (choiceAt (rw x) (indexValue (n (k x)) (iw x))).getD 0 false then 1 else 0)) e encBits :=
    blockWord_ppt hct hb0 (blockWord_ppt hct2 hg
      (bitsDropWithInput hL (unary_mul' (const 2) hk)))
  exact bitsAppend hi (bitsAppend ha (decWord_ppt hk (bitsGetDWithInput ha (const 1) false)
    hkey hhead))

theorem decOutWord_ppt (hk : ComputableInPolyTime k e encUnary)
    (hr : ComputableInPolyTime rw e encBits) (hL : ComputableInPolyTime Lw e encBits)
    (hi : ComputableInPolyTime iw e encBits) (hm : ComputableInPolyTime mw e encBits) :
    ComputableInPolyTime (fun x => decOutWord (k x) (rw x) (Lw x) (iw x) (mw x)) e encBits := by
  have hg := indexValue_ppt (n_ppt.comp hk) hi
  have ha : ComputableInPolyTime (fun x => choiceAt (rw x) (indexValue (n (k x)) (iw x))) e encBits :=
    blockWord_ppt (const 2) hg hr
  have hlab : ComputableInPolyTime (fun x => ((batch (k x)).labCode.pi 2).width) e encUnary :=
    (width_pi (Wire.width_bits label_ppt) (const 2)).comp hk
  have hbr : ComputableInPolyTime (fun x =>
      (Wire.branches ((batch (k x)).labCode.pi 2)).width) e encUnary :=
    (Wire.width_branches (width_pi (Wire.width_bits label_ppt) (const 2))).comp hk
  have hheads : ComputableInPolyTime (fun x => (headsCode (k x)).width) e encUnary :=
    (width_pi (width_pi Wire.width_ct (const 2)) n_ppt).comp hk
  exact xorWord_ppt (unary_mul' (const 2) (label_ppt.comp hk))
    (blockWord_ppt hlab (branchIndex_ppt ha) (blockWord_ppt hbr hg
      (bitsDropWithInput hL (unary_add' (unary_mul' (const 2) hk) hheads)))) hm

end PPT

/-! ### `decrypt` as one mapped fetch -/

/-- **`decrypt` at the masked codec**: one `.pad` fetch, added to the mask. -/
theorem decrypt_eq {k : ℕ} (r : (shape k).Receiver) (L : (shape k).Body) (DU : (batch k).SharedPub)
    (i : Fin (n k)) :
    Reads.decrypt r L DU i = (fun m : Fin 2 → (batch k).L => maskOf L i (r.choice i) + m) <$>
      Reads.fetch (shape k) .pad (i, r.choice i, decSeed r L i) := by
  unfold Reads.decrypt
  simp only [LayoutKernel.readPad_output]
  simp only [map_eq_bind_pure_comp, bind_assoc]
  rfl

theorem NoSample.decrypt {k : ℕ} (r : (shape k).Receiver) (L : (shape k).Body)
    (DU : (batch k).SharedPub) (i : Fin (n k)) : NoSample (Reads.decrypt r L DU i) := by
  rw [decrypt_eq]
  exact NoSample.map _ (NoSample.fetch _ _ _)

end CheckAux

/-! ### The compiled `decrypt` -/

section Compiled
open CheckAux
variable {Op : Type} [DecidableEq Op] {β : Type} {e : β ↪ List Bool} {κ : β → ℕ}

/-- **`Reads.decrypt` compiled** over any fetcher, for a receiver tape, a response body and a
group given by polynomial-time words. The output is the group's label pair. -/
def Compiled.decrypt (F : Fetcher Op e κ) (hκ : ComputableInPolyTime κ e encUnary)
    (r : (b : β) → (shape (κ b)).Receiver)
    (hr : ComputableInPolyTime (fun b => word (State.receiver (κ b)) (r b)) e encBits)
    (L : (b : β) → (shape (κ b)).Body)
    (hL : ComputableInPolyTime (fun b => word (Wire.body (κ b)) (L b)) e encBits)
    (DU : (b : β) → (batch (κ b)).SharedPub)
    (g : (b : β) → Fin (n (κ b)))
    (hg : ComputableInPolyTime (fun b => word (groupCode (κ b)) (g b)) e encBits) :
    Compiled F (fun b => (batch (κ b)).labCode.pi 2)
      (fun b => Reads.decrypt (r b) (L b) (DU b) (g b)) :=
  have f₁ := ComputableInPolyTime.fst e encBits
  Compiled.ofEq F (Compiled.map F
    (Compiled.fetch F hκ .pad (fun b => (g b, (r b).choice (g b), decSeed (r b) (L b) (g b)))
      ((decInWord_ppt hκ hr hL hg).of_enc_eq fun b =>
        congrArg encBits (decInWord_exact (κ b) (r b) (L b) (g b)).symm))
    (fun b (m : Fin 2 → (batch (κ b)).L) => maskOf (L b) (g b) ((r b).choice (g b)) + m)
    (fun x => decOutWord (κ x.1) (word (State.receiver (κ x.1)) (r x.1))
      (word (Wire.body (κ x.1)) (L x.1)) (word (groupCode (κ x.1)) (g x.1)) x.2)
    (decOutWord_ppt (hκ.comp f₁) (hr.comp f₁) (hL.comp f₁) (hg.comp f₁)
      (ComputableInPolyTime.snd e encBits))
    fun b m => decOutWord_exact (κ b) (r b) (L b) (g b) m)
    fun b => (decrypt_eq (r b) (L b) (DU b) (g b)).symm

end Compiled

end QromOT.BatchOT.Grouped.Lattice.Certified
