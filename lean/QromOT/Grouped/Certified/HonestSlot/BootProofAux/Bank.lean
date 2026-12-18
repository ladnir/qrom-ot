import QromOT.Grouped.Certified.HonestSlot.BootProofAux.Range
import QromOT.Grouped.Certified.Compile.Kernel.LayoutAux.Index

/-! # X5b (bank): the bank words of a seed word

The boot stores the banks of the tape's seeds with the modulus words of the side word
(`withModuli lm (localBank k c)`). Their bank words are computed from the seed word in
polynomial time by a fixed recursion over the twelve purposes (`bankW`): purpose `d` consumes
the block of `m * fw d k` bits of its coefficients and the next modulus word.

* `coeffWords w m b`: the coefficient words of a block (`coeffWords_coef`).
* `bankW_eq`: on a seed word, `bankW` is the bank word of the bank with the given moduli.
* `bankW_ppt`: `bankW` is polynomial time.
* `localBank_purposes`, `foreignBank_purposes`: the banks over `TableWords.purposes`.
* `seedLen`: the length of a seed word (`length_seed`, `seedLen_ppt`).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (length_word tagWord)
open QromOT.BatchOT.CertifiedHash (queryEncoding addressQuery seededQuery)
open Cslib.BinaryField (modulusBits)
open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encBits delimit)
open FourWay.LayoutKernel (blockWord blockWord_ppt block_pi)
open FS.Seeded FS.Growing Gate HonestSlotMachine SenderMachine TapeCode
open Wire (word_transfer)

/-! ### Coefficient words -/

/-- The coefficient words of a seed block: `m` blocks of `w` bits, reversed. -/
def coeffWords (w m : ℕ) (b : List Bool) : List (List Bool) :=
  ((List.range m).map fun i => blockWord w i b).reverse

theorem coeffWords_coef {w : ℕ} (hw : w ≠ 0) (m : ℕ) (c : Unit → Fin m → BinaryField w) :
    coeffWords w m (word (coefCode hw m) c) =
      (List.ofFn fun i => List.ofFn (BinaryField.equivBits hw (c () i))).reverse := by
  unfold coeffWords
  congr 1
  rw [List.map_range_eq_ofFn]
  congr 1
  funext i
  exact block_pi (fieldCode hw) (c ()) i

theorem coeffWords_ppt {I : Type} {e : I ↪ List Bool} {w m : I → ℕ} {b : I → List Bool}
    (hw : ComputableInPolyTime w e encUnary) (hm : ComputableInPolyTime m e encUnary)
    (hb : ComputableInPolyTime b e encBits) :
    ComputableInPolyTime (fun x => coeffWords (w x) (m x) (b x)) e (encList encBits) :=
  listReverseWithInput (mapWithInput (f := fun x i => blockWord (w x) i (b x))
    (ComputableInPolyTime.range.comp hm)
    (blockWord_ppt (hw.comp (fst e encUnary)) (snd e encUnary) (hb.comp (fst e encUnary))))

/-! ### Bank words -/

/-- The word of one bank entry. -/
def entryW (tag : List Bool) (a b : ℕ) (md : List Bool) (cs : List (List Bool)) : List Bool :=
  encProd encBits queryEncoding (tag, ((a, b), (md, cs)))

/-- **The bank word of a seed word**: purpose `d` consumes `m * fw d k` bits and one modulus
word; it stops when the modulus words run out (`withModuli` is a `zipWith`). -/
def bankW (inW ansW fw : Purpose → ℕ → ℕ) :
    List Purpose → ℕ → ℕ → List (List Bool) → List Bool → List Bool
  | [], _, _, _, _ => []
  | d :: ds, k, m, lm, sw =>
    if lm.isEmpty then [] else
      delimit (entryW (tagWord (purposeIndex d)) (inW d k) (ansW d k) (lm.headD [])
        (coeffWords (fw d k) m (sw.take (m * fw d k)))) ++
      bankW inW ansW fw ds k m lm.tail (sw.drop (m * fw d k))

/-- **`bankW` on a seed word** is the bank word of the bank with the given modulus words. -/
theorem bankW_eq (inW ansW fw : Purpose → ℕ → ℕ) (k m : ℕ) (mb : Purpose → List Bool)
    (cs : Purpose → List (List Bool)) (blk : Purpose → List Bool)
    (hblk : ∀ d, (blk d).length = m * fw d k) (hcs : ∀ d, coeffWords (fw d k) m (blk d) = cs d) :
    ∀ (ds : List Purpose) (lm : List (List Bool)),
      bankW inW ansW fw ds k m lm (ds.map blk).flatten =
        bankEncoding (withModuli lm
          (ds.map fun d => (tagWord (purposeIndex d), ((inW d k, ansW d k), (mb d, cs d)))))
  | [], lm => by
    cases lm <;> rfl
  | d :: ds, [] => rfl
  | d :: ds, md :: lm => by
    have ht : ((blk d) ++ (ds.map blk).flatten).take (m * fw d k) = blk d :=
      List.take_left' (hblk d)
    have hd : ((blk d) ++ (ds.map blk).flatten).drop (m * fw d k) = (ds.map blk).flatten :=
      List.drop_left' (hblk d)
    simp only [List.map_cons, List.flatten_cons, bankW, List.isEmpty_cons, Bool.false_eq_true,
      ite_false, List.headD_cons, List.tail_cons, ht, hd, hcs, bankW_eq inW ansW fw k m mb cs blk
        hblk hcs ds lm]
    rfl

theorem bankW_ppt (inW ansW fw : Purpose → ℕ → ℕ)
    (hin : ∀ d, ComputableInPolyTime (inW d) encUnary encUnary)
    (hans : ∀ d, ComputableInPolyTime (ansW d) encUnary encUnary)
    (hfw : ∀ d, ComputableInPolyTime (fw d) encUnary encUnary) :
    ∀ (ds : List Purpose) {I : Type} {e : I ↪ List Bool} {k m : I → ℕ}
      {lm : I → List (List Bool)} {sw : I → List Bool},
      ComputableInPolyTime k e encUnary → ComputableInPolyTime m e encUnary →
      ComputableInPolyTime lm e (encList encBits) → ComputableInPolyTime sw e encBits →
      ComputableInPolyTime (fun x => bankW inW ansW fw ds (k x) (m x) (lm x) (sw x)) e encBits
  | [], _, _, _, _, _, _, _, _, _, _ => (const []).of_enc_eq fun _ => rfl
  | d :: ds, I, e, k, m, lm, sw, hk, hm, hlm, hsw => by
    have hc := unary_mul' hm ((hfw d).comp hk)
    have hent : ComputableInPolyTime (fun x => entryW (tagWord (purposeIndex d)) (inW d (k x))
        (ansW d (k x)) ((lm x).headD []) (coeffWords (fw d (k x)) (m x)
          ((sw x).take (m x * fw d (k x))))) e encBits :=
      ((const _).prod ((((hin d).comp hk).prod ((hans d).comp hk)).prod
        ((listHeadDWithInput hlm (const [])).prod
          (coeffWords_ppt ((hfw d).comp hk) hm (bitsTakeWithInput hsw hc))))).of_enc_eq
        (encD := encBits) (encMid := encProd encBits queryEncoding) fun _ => rfl
    have hrest := bankW_ppt inW ansW fw hin hans hfw ds hk hm
      ((tail (encA := encBits)).comp hlm) (bitsDropWithInput hsw hc)
    exact (ComputableInPolyTime.ite ((listIsEmpty (encA := encBits)).comp hlm) (const [])
      (bitsAppend (ComputableInPolyTime.delimit.comp hent) hrest)).of_enc_eq fun _ => rfl

/-! ### The banks over the purposes -/

theorem localBank_purposes (k : ℕ) {m : ℕ} (c : Seed (polyHashes k) m) :
    localBank k c = TableWords.purposes.map fun d => (tagWord (purposeIndex d), localQuery k c d) := by
  rw [localBank, ← ofFn_purposes]
  simp only [Equiv.apply_symm_apply]

variable {Sid : Type} [Global.Session Sid]

theorem foreignBank_purposes (k : ℕ) {m : ℕ} (c : ForeignSeed (polyForeign Sid k) m) :
    foreignBank k c =
      TableWords.purposes.map fun d => (tagWord (purposeIndex d), foreignQuery Sid k c d) := by
  rw [foreignBank, ← ofFn_purposes]
  simp only [Equiv.apply_symm_apply]

/-! ### The two banks -/

/-- The widths of the local bank entries and seed blocks. -/
abbrev locIn (d : Purpose) (k : ℕ) : ℕ := (inputCode k d).width
abbrev locAns (d : Purpose) (k : ℕ) : ℕ := (answerCode k d).width
abbrev locFw (d : Purpose) (k : ℕ) : ℕ := fieldWidth k d

variable (Sid) in
abbrev forIn (d : Purpose) (k : ℕ) : ℕ := (Global.Session.wire (Sid := Sid)).width + (inputCode k d).width
variable (Sid) in
abbrev forFw (d : Purpose) (k : ℕ) : ℕ := foreignWidth Sid k d

theorem locIn_ppt (d : Purpose) : ComputableInPolyTime (locIn d) encUnary encUnary := inputWidth d
theorem locAns_ppt (d : Purpose) : ComputableInPolyTime (locAns d) encUnary encUnary := answerWidth d
theorem locFw_ppt (d : Purpose) : ComputableInPolyTime (locFw d) encUnary encUnary := fieldWidth_ppt d
theorem forIn_ppt (d : Purpose) : ComputableInPolyTime (forIn Sid d) encUnary encUnary :=
  unary_add' (const _) (inputWidth d)
theorem forFw_ppt (d : Purpose) : ComputableInPolyTime (forFw Sid d) encUnary encUnary :=
  foreignWidth_ppt d

/-- **The local bank word of a seed word.** -/
theorem localBankW (k m : ℕ) (c : Seed (polyHashes k) m) (lm : List (List Bool)) :
    bankW locIn locAns locFw TableWords.purposes k m lm (word (seedCode k m) c) =
      bankEncoding (withModuli lm (localBank k c)) := by
  rw [seed_word, localBank_purposes]
  exact bankW_eq locIn locAns locFw k m (fun d => modulusBits (fieldWidth k d))
    (fun d => (List.ofFn fun i => List.ofFn (BinaryField.equivBits (fieldWidth_ne k d) (c d () i))).reverse)
    (seedBlock k m c) (fun d => length_word _ _) (fun d => coeffWords_coef _ m (c d))
    TableWords.purposes lm

/-- **The foreign bank word of a seed word.** -/
theorem foreignBankW (k m : ℕ) (c : ForeignSeed (polyForeign Sid k) m) (lm : List (List Bool)) :
    bankW (forIn Sid) locAns (forFw Sid) TableWords.purposes k m lm
        (word (foreignSeedCode Sid k m) c) =
      bankEncoding (withModuli lm (foreignBank k c)) := by
  rw [foreignSeed_word, foreignBank_purposes]
  exact bankW_eq (forIn Sid) locAns (forFw Sid) k m (fun d => modulusBits (foreignWidth Sid k d))
    (fun d => (List.ofFn fun i =>
      List.ofFn (BinaryField.equivBits (foreignWidth_ne (Sid := Sid) k d) (c d () i))).reverse)
    (foreignBlock Sid k m c) (fun d => length_word _ _) (fun d => coeffWords_coef _ m (c d))
    TableWords.purposes lm

/-! ### Seed lengths -/

/-- The length of a seed word: `m * fw d k` bits per purpose. -/
def seedLen (fw : Purpose → ℕ → ℕ) (ds : List Purpose) (k m : ℕ) : ℕ :=
  (ds.map fun d => m * fw d k).sum

theorem seedLen_ppt (fw : Purpose → ℕ → ℕ) (hfw : ∀ d, ComputableInPolyTime (fw d) encUnary encUnary) :
    ∀ (ds : List Purpose) {I : Type} {e : I ↪ List Bool} {k m : I → ℕ},
      ComputableInPolyTime k e encUnary → ComputableInPolyTime m e encUnary →
      ComputableInPolyTime (fun x => seedLen fw ds (k x) (m x)) e encUnary
  | [], _, _, _, _, _, _ => (const 0).of_enc_eq fun _ => rfl
  | d :: ds, _, _, _, _, hk, hm =>
    (unary_add' (unary_mul' hm ((hfw d).comp hk)) (seedLen_ppt fw hfw ds hk hm)).of_enc_eq
      fun _ => rfl

theorem length_flatten_blocks (fw : Purpose → ℕ → ℕ) (k m : ℕ) (blk : Purpose → List Bool)
    (hblk : ∀ d, (blk d).length = m * fw d k) :
    ∀ ds : List Purpose, ((ds.map blk).flatten).length = seedLen fw ds k m
  | [] => rfl
  | d :: ds => by
    rw [List.map_cons, List.flatten_cons, List.length_append, hblk,
      length_flatten_blocks fw k m blk hblk ds]
    rfl

end QromOT.BatchOT.Grouped.Lattice.Certified.HonestBoot
