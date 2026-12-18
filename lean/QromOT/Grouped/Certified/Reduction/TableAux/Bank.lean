import QromOT.Grouped.Certified.Reduction.TableAux.Overlay

/-! # X4o (banks): the seeded tables of stored descriptor banks

The classical table view keeps its seeded part as **plain bank words** (`TableWords.Bank`): for
every tag, a binary query descriptor (widths, modulus word, coefficient words), exactly the words
the machine stores. Mirroring the binary `Efficiency/Sampling/Lookup.lean`, the modulus and the
coefficients are ordinary input words and are never validated: the typed semantics is *defined*
from the stored words, total on arbitrary banks.

* `valueOf k x w`: a word read as a value at `x`, bit by bit with `getD` (`(coords k d).reply`);
  `valueWord_valueOf`: its value word is `w` cut or padded to the answer width.
* **`bankTable k loc x = valueOf k x (seedWord (loc, fetchWord k x))`**: the local seeded table of a
  bank. `bankTable_local`: at the bank of a typed seed (`bankOf (localQuery k m c)`) it is the
  seeded table `Seeded.table (polyHashes k) c` (`seedWord_local`).
* **`bankBase k fb (t, x) = valueOf k x (seedWord (fb, foreignWord k (t, x)))`**: the foreign
  analogue (tag, session word, input part). `bankBase_foreign`: at the bank of a typed foreign
  seed it is `foreignTable (polyForeign Sid k) c'`.
* `bankWord ((k, loc), w)`: the seeded cell word cut or padded to the answer width of the tag
  of `w` (`answerWidthOf`); polynomial time (`bankWord_ppt`) and exact on fetch words for
  **every** bank (`bankWord_fetch`).
* `localBank_inj`, `foreignBank_inj`: the bank of a typed seed determines degree and seed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

namespace QromOT.BatchOT.Grouped.Lattice.Certified
open Cslib Cslib.Quantum Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word)
open QromOT.BatchOT.Global.CertifiedPartyUniform (tagWord length_word)
open QromOT.BatchOT.CertifiedHash (QueryData queryEval queryReply addressQuery pairWord)
open Turing.MultiTapeTM ComputableInPolyTime
open FS.Growing FourWay Seeded

namespace TableWords

/-! ### Reading a word as a value -/

/-- **A word read as a value** at `x`: its bits with `getD`, cut or padded to the answer width. -/
def valueOf (k : ℕ) (x : (shape k).Address) (w : List Bool) : (shape k).Value x :=
  (coords k x.1).reply fun j => w.getD j.val false

theorem valueWord_valueOf (k : ℕ) (x : (shape k).Address) (w : List Bool) :
    valueWord k x (valueOf k x w) = padWord (answerCode k x.1).width w := by
  rw [valueWord, valueOf, word_reply, padWord_eq]
  rfl

theorem valueOf_valueWord (k : ℕ) (x : (shape k).Address) (v : (shape k).Value x) :
    valueOf k x (valueWord k x v) = v := by
  apply (word (answerCode k x.1)).injective
  change valueWord k x _ = valueWord k x v
  rw [valueWord_valueOf, padWord, valueWord,
    List.take_left' (length_word (answerCode k x.1) v)]

theorem valueOf_pad (k : ℕ) (x : (shape k).Address) (w : List Bool) :
    valueOf k x (padWord (answerCode k x.1).width w) = valueOf k x w := by
  rw [valueOf, valueOf]
  congr 1
  funext j
  rw [padWord_eq, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt), List.getElem_ofFn]

/-! ### The local seeded table of a bank -/

/-- **The local seeded table of a stored bank**: the decoded seeded cell word at the fetch
word. Total: any bank, any modulus word. -/
def bankTable (k : ℕ) (loc : Bank) : (shape k).Table :=
  fun x => valueOf k x (seedWord (loc, fetchWord k x))

/-- **At the bank of a typed seed** the bank table is the seeded table. -/
theorem bankTable_local (k m : ℕ) (c : Seed (polyHashes k) m) :
    bankTable k (bankOf (localQuery k m c)) = Seeded.table (polyHashes k) c := by
  funext x
  rw [bankTable, seedWord_local, valueOf_valueWord]

/-- **The seeded cell word of a stored bank**, cut or padded to the answer width of the tag. -/
def bankWord (p : (ℕ × Bank) × List Bool) : List Bool :=
  padWord (answerWidthOf purposes (p.1.1, p.2)) (seedWord (p.1.2, p.2))

theorem bankWord_ppt :
    ComputableInPolyTime bankWord (encProd (encProd encUnary bankEnc) encBits) encBits := by
  have hq := fst (encProd encUnary bankEnc) encBits
  have hw := snd (encProd encUnary bankEnc) encBits
  have hn := (answerWidthOf_ppt purposes).comp (hq.fst'.prod hw)
  have hs := seedWord_ppt.comp (hq.snd'.prod hw)
  exact bitsTakeWithInput (bitsAppend hs ((bitsReplicate false).comp hn)) hn

/-- **Exactness on fetch words, for every bank.** -/
theorem bankWord_fetch (k : ℕ) (loc : Bank) (x : (shape k).Address) :
    bankWord ((k, loc), fetchWord k x) = valueWord k x (bankTable k loc x) := by
  obtain ⟨d, x⟩ := x
  rw [bankWord, bankTable, valueWord_valueOf,
    answerWidthOf_eq k _ d (tagKey_fetch k d x) purposes (mem_purposes d)]

/-! ### The foreign seeded table of a bank -/

variable {Sid : Type} [Global.Session Sid]

/-- The foreign seeded word of `(t, x)`: the tag of `x`, the session word of `t`, the input
part of `fetchWord k x`. -/
def foreignWord (k : ℕ) (p : Sid × (shape k).Address) : List Bool :=
  tagWord (purposeIndex p.2.1) ++
    (word Global.Session.wire p.1 ++ (fetchWord k p.2).drop (BitCode.tagWidth 12))

/-- **The foreign seeded table of a stored bank** (the analogue of `bankTable`). -/
def bankBase (k : ℕ) (fb : Bank) : Base (shape k) Sid :=
  fun p => valueOf k p.2 (seedWord (fb, foreignWord k p))

/-- **At the bank of a typed foreign seed** the bank base is the foreign seeded table. -/
theorem bankBase_foreign (k m : ℕ) (c : ForeignSeed (polyForeign Sid k) m) :
    bankBase k (bankOf (foreignQuery Sid k m c)) = foreignTable (polyForeign Sid k) c := by
  funext p
  obtain ⟨t, d, x⟩ := p
  have hq : bankQuery (bankOf (foreignQuery Sid k m c), foreignWord k (t, ⟨d, x⟩)) =
      foreignQuery Sid k m c d := by
    rw [bankQuery, tagKey, foreignWord, List.take_left' (length_tagWord _), lookup_bankOf,
      Option.getD_some]
  have hin : ((foreignWord k (t, ⟨d, x⟩)).drop (BitCode.tagWidth 12)).take
      ((Global.Session.wire (Sid := Sid)).width + (inputCode k d).width) =
      List.ofFn (pairWord Global.Session.wire.enc (inputCode k d).enc (t, x)) := by
    have ht := List.take_length_add_append (l₁ := word Global.Session.wire t)
      (l₂ := (fetchWord k ⟨d, x⟩).drop (BitCode.tagWidth 12)) (inputCode k d).width
    rw [length_word] at ht
    rw [foreignWord, List.drop_left' (length_tagWord _)]
    dsimp only
    rw [ht, input_fetch]
    change _ = List.ofFn (Fin.append _ _)
    rw [List.ofFn_fin_append]
    rfl
  change valueOf k ⟨d, x⟩ (seedWord (bankOf (foreignQuery Sid k m c), foreignWord k (t, ⟨d, x⟩))) = _
  rw [seedWord, hq]
  change valueOf k ⟨d, x⟩ (padWord (answerCode k d).width (queryEval (foreignQuery Sid k m c d,
    ((foreignWord k (t, ⟨d, x⟩)).drop (BitCode.tagWidth 12)).take
      ((Global.Session.wire (Sid := Sid)).width + (inputCode k d).width)))) = _
  rw [hin, valueOf_pad, foreignTable_apply, polyForeign_eval]
  rfl

/-! ### The bank of a typed seed determines the seed -/

theorem bankOf_inj {q q' : Purpose → QueryData} (h : bankOf q = bankOf q') (d : Purpose) :
    q d = q' d := by
  have hd := lookup_bankOf q d
  rw [h, lookup_bankOf] at hd
  exact (Option.some.inj hd).symm

theorem addressQuery_length {w m : ℕ} (hw : w ≠ 0) (a b : ℕ) (c : Fin m → BinaryField w) :
    (addressQuery hw a b c).2.2.length = m := by
  simp [addressQuery, QromOT.BatchOT.CertifiedHash.seededQuery]

theorem localBank_inj {k m m₂ : ℕ} {c : Seed (polyHashes k) m} {c₂ : Seed (polyHashes k) m₂}
    (h : bankOf (localQuery k m c) = bankOf (localQuery k m₂ c₂)) : m = m₂ ∧ HEq c c₂ := by
  have hm : m = m₂ := by
    have hl := congrArg (fun q : QueryData => q.2.2.length) (bankOf_inj h .matrix)
    simpa only [localQuery, addressQuery_length] using hl
  subst hm
  refine ⟨rfl, heq_of_eq ?_⟩
  funext d u
  cases u
  exact addressQuery_injective _ _ _ (bankOf_inj h d)

theorem foreignBank_inj {k m m₂ : ℕ} {c : ForeignSeed (polyForeign Sid k) m}
    {c₂ : ForeignSeed (polyForeign Sid k) m₂}
    (h : bankOf (foreignQuery Sid k m c) = bankOf (foreignQuery Sid k m₂ c₂)) :
    m = m₂ ∧ HEq c c₂ := by
  have hm : m = m₂ := by
    have hl := congrArg (fun q : QueryData => q.2.2.length) (bankOf_inj h .matrix)
    simpa only [foreignQuery, addressQuery_length] using hl
  subst hm
  refine ⟨rfl, heq_of_eq ?_⟩
  funext d u
  cases u
  exact addressQuery_injective _ _ _ (bankOf_inj h d)

end TableWords

end QromOT.BatchOT.Grouped.Lattice.Certified
