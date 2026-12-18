import QromOT.Grouped.Certified.Reduction.Gate.Budget
import QromOT.Grouped.Certified.Reduction.Gate.Run
import QromOT.Grouped.Certified.Codes.AddressInput
import QromOT.Grouped.Certified.Honest.State
import QromOT.Grouped.Certified.Reduction.Gate.BankParam

/-! # X4m1 (boot): the state of the uniform sender machine and its deterministic boot

The uniform corrupt-sender reduction machine (`Sender/Machine.lean`) keeps, at security parameter
`k`, a `SenderState Sid k`:

* the stored descriptor banks `loc`, `for` of the local and foreign seeded tables (plain words,
  modulus words included, never validated; audit 4, fix (b)) with a proof `wf` that they are well
  formed at `k` (`Gate.WellFormed`: tags, widths, word lengths); at a tape they are the banks of
  the tape's seeds (`localBank`, `foreignBank`), and `tapeState_view` gives `TableView.ofSeeds`,
* the boot patch `patch` (typed entries, first match wins),
* the programmed cache `cache` (`CacheList`, every session, newest batch first),
* the memory of both honest parties `memory`.

`SenderState.view sid st` is X4o's classical table view of the state (its cache is the local part
`localEntries sid st.cache`), `SenderState.rows st` the foreign overlay rows of the whole cache
(`foreignRows`), and `SenderState.param sid st = viewParam sid (st.view sid) st.rows` the gate
parameter of a public evaluation (X4g3).

## Boot

The machine is booted from the input word of `sender_mixture_aux`,

  `inputWord tw cw aux x = encProd (encProd (tw, encProd (cw, aux)), x)`

with `tw` the tape word, `cw` the context word, `aux = auxWord (b, A, a) z` the slots `(b, A, a)`
(`slotCode`, seven bits) followed by the caller's own input `z`, and `x` the sample word. The boot
`bootState Q k w` is a total deterministic function of `k` and `w`:

* it parses the four parts with `undelimit`/`dropDelimited` (`tapePart`, `contextPart`,
  `auxPart`, `samplePart`);
* it decodes the tape with the fixed-width code `tapeCode Sid k (Q.eval k)` (`tapeOf`, `readSome`);
  on failure it returns the explicit `defaultState k` (the default banks `defaultLoc`,
  `defaultFor`, empty lists, the default memory `memoryCodeX2.dflt k`);
* it reads the slots with `readWord slotCode (0, ∅, 0)` (`slotsOf`), the challenge with
  `challengeOf k (assembleWord (k, encProd (cw, x)))` (`bootChallenge`), and returns
  `tapeState t b A a ch`: the tape's seeds, the patch `tapePatch (rowList k) (indexList k) …`,
  the empty cache and the memory `t.memory b`.

`rowList k` and `indexList k` are explicit duplicate-free lists covering the rows and the bank
indices (`mem_rowList`, `nodup_rowList`, `mem_indexList`, `nodup_indexList`), as consumed by
`fixedTest_gate` and `sender_scratch`.

**`bootState_input`**: on the input word of a tape, context, slots, caller input and sample the
boot is `tapeState` at the challenge of `sender_mixture_aux`. `callerInput_input`: the caller's
input is recovered by `callerInput`.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
namespace QromOT.BatchOT.Grouped.Lattice.Certified.SenderMachine
open Cslib Cslib.Quantum Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Quantum
open QromOT.BatchOTq QromOT.BatchOT.Grouped.Shape QromOT.BatchOT.Grouped.Shape.Encoding
open QromOT.BatchOT.Grouped.Lattice.FourWay QromOT.BatchOT.Grouped.Lattice.Certified.Seeded
open QromOT.BatchOT.Global.CertifiedNetworkPorts (word readWord readWord_word)
open Cslib.Encoding (encProd encBits undelimit dropDelimited undelimit_delimit_append
  dropDelimited_delimit_append)
open FS.Seeded FS.Growing Direct Gate

/-! ### Canonical lists of rows and bank indices -/

/-- The rows `G = Fin (n k)` in increasing order. -/
def rowList (k : ℕ) : List (shape k).G := List.finRange (n k)

theorem mem_rowList (k : ℕ) (g : (shape k).G) : g ∈ rowList k := List.mem_finRange g

theorem nodup_rowList (k : ℕ) : (rowList k).Nodup := List.nodup_finRange _

/-- The four branches in the order of `digitEquiv`. -/
def digitList : List Layout.Digit := (List.finRange 4).map digitEquiv.symm

theorem mem_digitList (d : Layout.Digit) : d ∈ digitList :=
  List.mem_map.mpr ⟨digitEquiv d, List.mem_finRange _, digitEquiv.symm_apply_apply d⟩

theorem nodup_digitList : digitList.Nodup :=
  (List.nodup_finRange 4).map digitEquiv.symm.injective

/-- The bank indices `G × A`, row-major. -/
def indexList (k : ℕ) : List (shape k).Index := rowList k ×ˢ digitList

theorem mem_indexList (k : ℕ) (j : (shape k).Index) : j ∈ indexList k :=
  List.mem_product.mpr ⟨mem_rowList k j.1, mem_digitList j.2⟩

theorem nodup_indexList (k : ℕ) : (indexList k).Nodup :=
  (nodup_rowList k).product nodup_digitList

/-! ### The slots `(b, A, a)` -/

/-- A set of branches as its four membership bits, in the order of `digitEquiv`. -/
def finsetEquiv : Finset Layout.Digit ≃ (Fin 4 → Bool) where
  toFun A i := decide (digitEquiv.symm i ∈ A)
  invFun f := Finset.univ.filter fun d => f (digitEquiv d) = true
  left_inv A := by ext d; simp
  right_inv f := by funext i; simp

/-- The slots of the sender column test: the column `b`, the hybrid set `A`, the column `a`. -/
abbrev Slots := Layout.Digit × Finset Layout.Digit × Layout.Digit

/-- **The slot code**: two bits, four membership bits, two bits. -/
def slotCode : BitCode Slots :=
  digitCode.prod (((BitCode.bits 4).transfer finsetEquiv).prod digitCode)

/-! ### Partial decoding of a fixed-width word -/

/-- The value of a word of a fixed-width code, if it is one. -/
def readSome {X : Type} (c : BitCode X) (w : List Bool) : Option X :=
  if h : w.length = c.width then c.dec (fun i => w[Fin.cast h.symm i]) else none

theorem readSome_word {X : Type} (c : BitCode X) (x : X) : readSome c (word c x) = some x := by
  have hw : (word c x).length = c.width := List.length_ofFn
  have hr : (fun i : Fin c.width => (word c x)[Fin.cast hw.symm i]) = c.enc x := by
    funext i
    change (List.ofFn (c.enc x))[i.val] = c.enc x i
    simp
  simp only [readSome, hw, ↓reduceDIte, hr, c.dec_enc]

/-! ### The input word -/

/-- The auxiliary side input: the slot word, then the caller's own input `z`. -/
def auxWord (sl : Slots) (z : List Bool) : List Bool := encProd encBits encBits (word slotCode sl, z)

/-- **The input word of the machine** (the input of `sender_mixture_aux`): tape word `tw`, context
word `cw`, auxiliary word `aux`, sample word `x`. -/
def inputWord (tw cw aux x : List Bool) : List Bool :=
  encProd encBits encBits (encProd encBits encBits (tw, encProd encBits encBits (cw, aux)), x)

/-- The tape part of an input word. -/
def tapePart (w : List Bool) : List Bool := undelimit (undelimit w)

/-- The context part of an input word. -/
def contextPart (w : List Bool) : List Bool := undelimit (dropDelimited (undelimit w))

/-- The auxiliary part of an input word. -/
def auxPart (w : List Bool) : List Bool := dropDelimited (dropDelimited (undelimit w))

/-- The sample part of an input word. -/
def samplePart (w : List Bool) : List Bool := dropDelimited w

/-- The slots of an input word (`(0, ∅, 0)` if the slot word is not a code word). -/
def slotsOf (w : List Bool) : Slots := readWord slotCode (0, ∅, 0) (undelimit (auxPart w))

/-- The caller's own input carried by an input word. -/
def callerInput (w : List Bool) : List Bool := dropDelimited (auxPart w)

/-- The challenge of an input word: the challenge word assembled from the context and sample
parts. -/
def bootChallenge (k : ℕ) (w : List Bool) : Switch.Challenge (shape k) :=
  challengeOf k (assembleWord (k, encProd encBits encBits (contextPart w, samplePart w)))

section Parts
variable (tw cw aux x : List Bool)

@[simp] theorem tapePart_input : tapePart (inputWord tw cw aux x) = tw := by
  simp [tapePart, inputWord, Cslib.Encoding.encProd]

@[simp] theorem contextPart_input : contextPart (inputWord tw cw aux x) = cw := by
  simp [contextPart, inputWord, Cslib.Encoding.encProd]

@[simp] theorem auxPart_input : auxPart (inputWord tw cw aux x) = aux := by
  simp [auxPart, inputWord, Cslib.Encoding.encProd]

@[simp] theorem samplePart_input : samplePart (inputWord tw cw aux x) = x := by
  simp [samplePart, inputWord, Cslib.Encoding.encProd]

@[simp] theorem slotsOf_input (sl : Slots) (z : List Bool) :
    slotsOf (inputWord tw cw (auxWord sl z) x) = sl := by
  simp only [slotsOf, auxPart_input, auxWord, Cslib.Encoding.encProd, Function.Embedding.coeFn_mk,
    undelimit_delimit_append]
  exact readWord_word slotCode _ sl

@[simp] theorem callerInput_input (sl : Slots) (z : List Bool) :
    callerInput (inputWord tw cw (auxWord sl z) x) = z := by
  simp [callerInput, auxWord, Cslib.Encoding.encProd]

theorem bootChallenge_input (k : ℕ) :
    bootChallenge k (inputWord tw cw aux x) =
      challengeOf k (assembleWord (k, encProd encBits encBits (cw, x))) := by
  simp only [bootChallenge, contextPart_input, samplePart_input]

end Parts

/-! ### The machine state -/

variable (Sid : Type) [Global.Session Sid]

/-- **The state of the uniform sender machine** at security parameter `k`: the stored descriptor
banks of both seeded tables (plain words, modulus words included, never validated; audit 4,
fix (b)), well formed at `k` (`WellFormed`: tags, widths and word lengths only), the boot patch,
the programmed cache (all sessions) and the parties' memory. -/
structure SenderState (k : ℕ) where
  /-- The stored local descriptor bank. -/
  loc : Bank
  /-- The stored foreign descriptor bank. -/
  «for» : Bank
  /-- The stored banks are well formed at `k`. -/
  wf : WellFormed Sid k loc «for» = true
  /-- The boot patch, first match wins. -/
  patch : List (Σ x : (shape k).Address, (shape k).Value x)
  /-- The programmed cache of every session, newest batch first. -/
  cache : CacheList (shape k) Sid
  /-- The memory of both parties. -/
  memory : (shape k).Memory

variable {Sid}

namespace SenderState
variable {k : ℕ} (st : SenderState Sid k)

/-- **The classical table view of a state** (X4o): the stored banks, the patch and the local
cells of the cache. -/
def view [DecidableEq Sid] (sid : Sid) : TableView Sid :=
  ⟨k, st.loc, st.for, st.patch, localEntries sid st.cache⟩

@[simp] theorem view_k [DecidableEq Sid] (sid : Sid) : (st.view sid).k = k := rfl

/-- The foreign overlay rows of the whole cache. -/
def rows : Gate.Rows := foreignRows k st.cache

/-- **The gate parameter of a public evaluation** (X4g3 `viewParam`). -/
def param [DecidableEq Sid] (sid : Sid) : GateData := viewParam sid (st.view sid) st.rows

end SenderState

/-! ### Boot -/

/-- **The default state**: the default banks (zero modulus words, no coefficient), empty patch
and cache, the default memory. -/
def defaultState (k : ℕ) : SenderState Sid k :=
  ⟨defaultLoc k, defaultFor Sid k, wellFormed_default k, [], [], memoryCodeX2.dflt k⟩

/-- **The state booted from a tape**, slots and challenge: the banks of the tape's seeds, the boot
patch over the canonical lists, the empty cache and the memory of column `b`. -/
def tapeState {k Q : ℕ} (t : SenderTape Sid k Q) (b : (shape k).A) (A : Finset (shape k).A)
    (a : (shape k).A) (ch : Switch.Challenge (shape k)) : SenderState Sid k :=
  ⟨localBank k t.seed, foreignBank k t.foreign, wellFormed_seeds k t.seed t.foreign,
    tapePatch (rowList k) (indexList k) t b A a ch, [], t.memory b⟩

/-- **The view of a tape state** is the view of the tape's typed seeds. -/
theorem tapeState_view [DecidableEq Sid] {k Q : ℕ} (t : SenderTape Sid k Q) (b : (shape k).A)
    (A : Finset (shape k).A) (a : (shape k).A) (ch : Switch.Challenge (shape k))
    (c : CacheList (shape k) Sid) (m : (shape k).Memory) (sid : Sid) :
    ({tapeState t b A a ch with cache := c, memory := m} : SenderState Sid k).view sid =
      TableView.ofSeeds k t.seed t.foreign (tapePatch (rowList k) (indexList k) t b A a ch)
        (localEntries sid c) := rfl

variable (Sid) in
/-- The tape of an input word, for the tape format `Q.eval k`. -/
def tapeOf (Q : Polynomial ℕ) (k : ℕ) (w : List Bool) : Option (SenderTape Sid k (Q.eval k)) :=
  readSome (tapeCode Sid k (Q.eval k)) (tapePart w)

variable (Sid) in
/-- **The boot of the uniform sender machine**: a total deterministic function of `k` and the input
word. -/
def bootState (Q : Polynomial ℕ) (k : ℕ) (w : List Bool) : SenderState Sid k :=
  match tapeOf Sid Q k w with
  | none => defaultState k
  | some t => tapeState t (slotsOf w).1 (slotsOf w).2.1 (slotsOf w).2.2 (bootChallenge k w)

/-- **The boot on an input word** is the tape state at the challenge of `sender_mixture_aux`. -/
theorem bootState_input (Q : Polynomial ℕ) (k : ℕ) (t : SenderTape Sid k (Q.eval k))
    (b : (shape k).A) (A : Finset (shape k).A) (a : (shape k).A) (cw z x : List Bool) :
    bootState Sid Q k (inputWord (tapeWord Sid k (Q.eval k) t) cw (auxWord (b, A, a) z) x) =
      tapeState t b A a (challengeOf k (assembleWord (k, encProd encBits encBits (cw, x)))) := by
  have ht : tapeOf Sid Q k (inputWord (tapeWord Sid k (Q.eval k) t) cw (auxWord (b, A, a) z) x) =
      some t := by
    rw [tapeOf, tapePart_input]
    exact readSome_word _ t
  rw [bootState, ht, slotsOf_input, bootChallenge_input]

end QromOT.BatchOT.Grouped.Lattice.Certified.SenderMachine
