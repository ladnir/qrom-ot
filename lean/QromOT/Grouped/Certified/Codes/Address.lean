import QromOT.Grouped.Certified.Codes.AddressInput

/-! # W2a: the oracle address code `Sid × (shape k).Address`

Layout of the code word of `(s, ⟨d, x⟩)` (`address_word`):

```
word Session.wire s ++ tagWord (purposeIndex d) ++ word (inputCode k d) x ++ 0 ^ (inputMax k - |inputCode k d|)
```

that is, the session code, the purpose tag in `tagWidth 12 = 4` binary digits, the input code,
and zeros up to the widest input code. The width is fixed for each `k` (`addressWidth_ppt`), the
decoder accepts exactly the code words (`BitCode` contract; uniform validator
`addressValidity`), and encoding and the field projections are word programs:

* `addressOf_ppt`, `addressOf_word`: from the input's code word to the address word;
* `sidPart`, `tagPart`, `inputPart` (`*_ppt`, `*_word`): from an address word back to the session
  word, the tag word and the input's code word.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.FourWay

open Cslib Cslib.Crypto.Protocols.UC.Quantum
open Turing.MultiTapeTM ComputableInPolyTime
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape
open FS.Growing FS.Asym
open Global Global.CertifiedPartyUniform Global.CertifiedNetworkPorts

/-- The purpose tags. -/
def purposeIndex : Purpose ≃ Fin 12 where
  toFun
    | .matrix => 0 | .shared => 1 | .inner => 2 | .outer => 3 | .pad => 4 | .check => 5
    | .tweak => 6 | .tag => 7 | .output => 8 | .first => 9 | .bind => 10 | .challenge => 11
  invFun i := ![.matrix, .shared, .inner, .outer, .pad, .check, .tweak, .tag, .output,
    .first, .bind, .challenge] i
  left_inv d := by cases d <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The input codes, indexed by tag. -/
abbrev inputAt (k : ℕ) (i : Fin 12) : BitCode ((shape k).Input (purposeIndex.symm i)) :=
  inputCode k (purposeIndex.symm i)

/-- The width of the widest input code. -/
abbrev inputMax (k : ℕ) : ℕ := maxWidth (fun k => inputAt k) k

/-- Re-index an address by its tag. -/
def spread (k : ℕ) : (shape k).Address ≃ Σ i : Fin 12, (shape k).Input (purposeIndex.symm i) where
  toFun p := ⟨purposeIndex p.1,
    cast (congrArg (shape k).Input (purposeIndex.symm_apply_apply p.1).symm) p.2⟩
  invFun q := ⟨purposeIndex.symm q.1, q.2⟩
  left_inv := by
    rintro ⟨d, x⟩
    exact Sigma.ext (purposeIndex.symm_apply_apply d) (cast_heq _ _)
  right_inv := by
    rintro ⟨i, y⟩
    exact Sigma.ext (purposeIndex.apply_symm_apply i) (cast_heq _ _)

/-- **The address code**: the session code, then the tagged input code. -/
def addressCode (Sid : Type) [Session Sid] (k : ℕ) : BitCode (Sid × (shape k).Address) :=
  (Session.wire (Sid := Sid)).prod ((BitCode.tagged (inputAt k)).transfer (spread k))

theorem word_cast_input (k : ℕ) {d d' : Purpose} (h : d = d') (x : (shape k).Input d) :
    word (inputCode k d') (cast (congrArg (shape k).Input h) x) = word (inputCode k d) x := by
  subst h; rfl

theorem inputAt_width (k : ℕ) (d : Purpose) :
    (inputAt k (purposeIndex d)).width = (inputCode k d).width := by
  have h : ∀ d', d' = d → (inputCode k d').width = (inputCode k d).width := by rintro _ rfl; rfl
  exact h _ (purposeIndex.symm_apply_apply d)

theorem le_inputMax (k : ℕ) (d : Purpose) : (inputCode k d).width ≤ inputMax k := by
  rw [← inputAt_width]
  exact BitCode.le_supWidth _ _ _

/-- **The address word.** -/
theorem address_word {Sid : Type} [Session Sid] (k : ℕ) (s : Sid) (d : Purpose)
    (x : (shape k).Input d) :
    word (addressCode Sid k) (s, ⟨d, x⟩) =
      word Session.wire s ++ tagWord (purposeIndex d) ++ word (inputCode k d) x ++
        List.replicate (inputMax k - (inputCode k d).width) false := by
  rw [addressCode, word_prod]
  change word Session.wire s ++ word (BitCode.tagged (inputAt k)) ⟨purposeIndex d,
    cast (congrArg (shape k).Input (purposeIndex.symm_apply_apply d).symm) x⟩ = _
  rw [word_tagged (A := fun k => inputAt k) k, inputAt_width]
  erw [word_cast_input]
  · simp only [List.append_assoc]
  · exact (purposeIndex.symm_apply_apply d).symm

theorem length_tagWord (i : Fin 12) : (tagWord i).length = BitCode.tagWidth 12 :=
  List.length_ofFn

/-! ### Widths -/

theorem inputMax_ppt : ComputableInPolyTime inputMax encUnary encUnary :=
  maxWidth_ppt (A := fun k => inputAt k) fun i => inputWidth (purposeIndex.symm i)

/-- **The address width** is computable from the unary parameter. -/
theorem addressWidth_ppt (Sid : Type) [Session Sid] : HasWidth (addressCode Sid) :=
  width_prod (const _) (width_tagged (A := fun k => inputAt k) fun i => inputWidth (purposeIndex.symm i))

theorem addressCode_width (Sid : Type) [Session Sid] (k : ℕ) :
    (addressCode Sid k).width = (Session.wire (Sid := Sid)).width + (BitCode.tagWidth 12 + inputMax k) :=
  rfl

theorem address_poly (Sid : Type) [Session Sid] :
    PolynomiallyBounded (fun k => (addressCode Sid k).width) :=
  ppt_bound (addressWidth_ppt Sid)

/-! ### Validity -/

/-- **Uniform validation of address words**: a word is accepted iff it is the code of some
session and address. -/
theorem addressValidity (Sid : Type) [Session Sid] : HasValidation (addressCode Sid) :=
  valid_prod (valid_const _)
    (valid_transfer _ _ (valid_tagged (A := fun k => inputAt k)
      (fun i => inputValidity (purposeIndex.symm i)) (fun i => inputWidth (purposeIndex.symm i))))
    (const _)

/-! ### Encoding and projections as word programs -/

/-- The address word from the input's code word. -/
def addressOf {Sid : Type} [Session Sid] (s : Sid) (d : Purpose) (p : SizedWord) : List Bool :=
  word Session.wire s ++ tagWord (purposeIndex d) ++ p.2 ++
    List.replicate (inputMax p.1 - (inputCode p.1 d).width) false

theorem addressOf_word {Sid : Type} [Session Sid] (s : Sid) (d : Purpose) (k : ℕ)
    (x : (shape k).Input d) :
    addressOf s d (k, word (inputCode k d) x) = word (addressCode Sid k) (s, ⟨d, x⟩) :=
  (address_word k s d x).symm

theorem addressOf_ppt {Sid : Type} [Session Sid] (s : Sid) (d : Purpose) :
    ComputableInPolyTime (addressOf s d) encSizedWord encBits := by
  have hk : ComputableInPolyTime (Prod.fst : SizedWord → ℕ) encSizedWord encUnary :=
    ComputableInPolyTime.fst _ _
  have hw : ComputableInPolyTime (Prod.snd : SizedWord → List Bool) encSizedWord encBits :=
    ComputableInPolyTime.snd _ _
  exact bitsAppend (bitsAppend (const _) hw)
    ((bitsReplicate false).comp (unary_sub' (inputMax_ppt.comp hk) ((inputWidth d).comp hk)))

/-- The session part of an address word. -/
def sidPart (Sid : Type) [Session Sid] (w : List Bool) : List Bool :=
  w.take (Session.wire (Sid := Sid)).width

/-- The tag part of an address word. -/
def tagPart (Sid : Type) [Session Sid] (w : List Bool) : List Bool :=
  (w.drop (Session.wire (Sid := Sid)).width).take (BitCode.tagWidth 12)

/-- The input part of an address word with purpose `d`. -/
def inputPart (Sid : Type) [Session Sid] (d : Purpose) (p : SizedWord) : List Bool :=
  (p.2.drop ((Session.wire (Sid := Sid)).width + BitCode.tagWidth 12)).take (inputCode p.1 d).width

theorem sidPart_word {Sid : Type} [Session Sid] (k : ℕ) (s : Sid) (d : Purpose)
    (x : (shape k).Input d) :
    sidPart Sid (word (addressCode Sid k) (s, ⟨d, x⟩)) = word Session.wire s := by
  rw [address_word, sidPart, List.append_assoc, List.append_assoc, ← length_word Session.wire s]
  simp

theorem tagPart_word {Sid : Type} [Session Sid] (k : ℕ) (s : Sid) (d : Purpose)
    (x : (shape k).Input d) :
    tagPart Sid (word (addressCode Sid k) (s, ⟨d, x⟩)) = tagWord (purposeIndex d) := by
  rw [address_word, tagPart, List.append_assoc, List.append_assoc, ← length_word Session.wire s,
    List.drop_left, ← length_tagWord (purposeIndex d)]
  simp

theorem inputPart_word {Sid : Type} [Session Sid] (k : ℕ) (s : Sid) (d : Purpose)
    (x : (shape k).Input d) :
    inputPart Sid d (k, word (addressCode Sid k) (s, ⟨d, x⟩)) = word (inputCode k d) x := by
  rw [address_word, inputPart]
  dsimp only
  rw [← length_word Session.wire s, ← length_tagWord (purposeIndex d),
    ← length_word (inputCode k d) x, ← List.length_append, List.append_assoc,
    List.append_assoc, ← List.append_assoc (word Session.wire s), List.drop_left]
  simp

/-- Purposes are distinguished by their tags. -/
theorem tagWord_injective : Function.Injective (fun d : Purpose => tagWord (purposeIndex d)) := by
  intro d d' h
  have h1 : BitCode.natBits (BitCode.tagWidth 12) (purposeIndex d).val =
      BitCode.natBits (BitCode.tagWidth 12) (purposeIndex d').val := List.ofFn_injective h
  exact purposeIndex.injective (Fin.ext (BitCode.natBits_inj
    (lt_of_lt_of_le (purposeIndex d).isLt (BitCode.le_two_pow_tagWidth 12))
    (lt_of_lt_of_le (purposeIndex d').isLt (BitCode.le_two_pow_tagWidth 12)) h1))

theorem sidPart_ppt (Sid : Type) [Session Sid] :
    ComputableInPolyTime (sidPart Sid) encBits encBits :=
  bitsTakeWithInput id' (const _)

theorem tagPart_ppt (Sid : Type) [Session Sid] :
    ComputableInPolyTime (tagPart Sid) encBits encBits :=
  bitsTakeWithInput (bitsDropWithInput id' (const _)) (const _)

theorem inputPart_ppt (Sid : Type) [Session Sid] (d : Purpose) :
    ComputableInPolyTime (inputPart Sid d) encSizedWord encBits := by
  have hk : ComputableInPolyTime (Prod.fst : SizedWord → ℕ) encSizedWord encUnary :=
    ComputableInPolyTime.fst _ _
  have hw : ComputableInPolyTime (Prod.snd : SizedWord → List Bool) encSizedWord encBits :=
    ComputableInPolyTime.snd _ _
  exact bitsTakeWithInput (bitsDropWithInput hw (const _)) ((inputWidth d).comp hk)

end QromOT.BatchOT.Grouped.Lattice.FourWay
